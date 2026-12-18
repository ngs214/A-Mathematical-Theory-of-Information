import Information.RankMeans
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
open Real Finset Filter
open scoped Classical Topology
namespace Info.Rank.Bsc
abbrev Ω := Bool × Bool
abbrev X : Ω → Bool := Prod.fst
abbrev U : Ω → Unit := fun _ => ()
abbrev Y : Ω → Bool := Prod.snd
variable {a : ℝ}
def channel (ha : 0 < a) (hb : a < 1/2) : Law Ω where
  mass u := if u.1 = u.2 then (1/2+a)/2 else (1/2-a)/2
  pos u := by split <;> linarith
  total := by simp [Fintype.sum_prod_type];ring

variable (ha : 0 < a) (hb : a < 1/2)
def mean (a : ℝ) := (1/2+a)*logb 2 (1+2*a)+(1/2-a)*logb 2 (1-2*a)

theorem priors (x y : Bool) : prob (channel ha hb) X U (x,y) = 1/2 ∧
    prob (channel ha hb) X Y (x,y) = if x=y then 1/2+a else 1/2-a := by
  cases x <;> cases y <;> rw [prob_eq,prob_eq] <;>
    simp [atom,Fintype.sum_prod_type,X,Y,U,channel] <;> constructor <;> ring_nf

theorem per_letter (x y : Bool) :
    density (channel ha hb) X U X Y (x,y) =
    if x=y then logb 2 (1+2*a) else logb 2 (1-2*a) := by
  rw [density,(priors ha hb x y).1,(priors ha hb x y).2]
  split <;> congr 1 <;> ring

theorem harmonic_mean (s : ∀ n, Orders (channel ha hb) X U (n+1))
    (t : ∀ n, Orders (channel ha hb) X Y (n+1)) :
    Tendsto (fun n => ((channel ha hb).pair (aux (Nat.succ_pos n))).mean (saving (s n) (t n)))
      atTop (𝓝 (mean a)) := by
  have lim := mean_saving_limit s t
  rw [← density_mean] at lim
  convert lim using 2
  unfold Law.mean
  simp only [Fintype.sum_prod_type,per_letter]
  simp [channel,mean]
  ring

lemma both {I : Type} [Fintype I] {w : I → ℝ} (s : Sorted w) (x y : I)
    (h : Fintype.card I ≤ 2) (ne : x ≠ y) :
    (s.rank x = 1 ∧ s.rank y = 2) ∨ (s.rank x = 2 ∧ s.rank y = 1) := by
  have k : (s.ord x).val ≠ (s.ord y).val := fun e => ne (s.ord.injective (Fin.ext e))
  have t : ((s.ord x).val=0 ∧ (s.ord y).val=1) ∨ ((s.ord x).val=1 ∧ (s.ord y).val=0) := by omega
  rcases t with ⟨e,f⟩|⟨e,f⟩ <;> norm_num [Sorted.rank,idx,e,f]

local instance (priority := 2000) : DecidableEq Bool := fun x y => Classical.propDecidable (x=y)
local instance (priority := 2000) : DecidableEq Unit := fun x y => Classical.propDecidable (x=y)
lemma row_card {Z : Type} (W : Ω → Z) (v : Values W) : Fintype.card (Row X W v × Fin 1) ≤ 2 := by
  rw [Fintype.card_prod,Fintype.card_fin,mul_one]
  exact (Fintype.card_le_of_injective (fun u : Row X W v => u.val) Subtype.val_injective).trans
    (by simp)

set_option maxHeartbeats 650000 in
theorem before (s : Orders (channel ha hb) X U 1) :
    logb 2 (R s ((false,false),0)) + logb 2 (R s ((true,false),0)) = 1 := by
  let b := tag X U (false,false)
  let c := tag X U (true,false)
  have ne : (b.2,(0:Fin 1)) ≠ (c.2,(0:Fin 1)) := by
    intro e
    have h : false = true := congrArg (fun p : Row X U b.1 × Fin 1 => p.1.val) e
    contradiction
  have h := both (s b.1) (b.2,0) (c.2,0) (row_card U b.1) ne
  change (R s ((false,false),0) = 1 ∧ R s ((true,false),0) = 2) ∨
    (R s ((false,false),0) = 2 ∧ R s ((true,false),0) = 1) at h
  rcases h with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;> norm_num [logb, (log_pos (by norm_num : (1:ℝ)<2)).ne']

theorem after (t : Orders (channel ha hb) X Y 1) (y : Bool) :
    R t ((y,y),0) = 1 ∧ R t ((!y,y),0) = 2 := by
  let b := tag X Y (y,y)
  let c := tag X Y (!y,y)
  have h := both (t b.1) (b.2,0) (c.2,0) (row_card Y b.1) (by
    intro e
    have h : y = !y := congrArg (fun p : Row X Y b.1 × Fin 1 => p.1.val) e
    cases y <;> contradiction)
  apply h.resolve_right
  intro eq
  have le : (t b.1).ord (c.2,0) ≤ (t b.1).ord (b.2,0) := by
    rw [Fin.le_def]
    have hl : (t b.1).rank (c.2,0) ≤ (t b.1).rank (b.2,0) := by rw [eq.1,eq.2];norm_num
    simpa [Sorted.rank,idx] using hl
  have ne := (t b.1).sorted le
  change prob (channel ha hb) X Y (y,y) / idx (0:Fin 1) ≤
    prob (channel ha hb) X Y (!y,y) / idx (0:Fin 1) at ne
  rw [(priors ha hb _ _).2,(priors ha hb _ _).2] at ne
  cases y <;> simp [idx] at ne <;> linarith
end Info.Rank.Bsc
