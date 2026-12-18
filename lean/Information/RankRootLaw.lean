import Information.RankMerged
import Information.RankDecline

/-! The normalized root directions of the actual merged columns and the
    finite mass at each direction, observations.tex 227–234, 237–238. -/
noncomputable section
namespace Info.Rank.Rays
open Finset Real Info.Tables
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {L m : ℕ}
variable (p : Law X) (K : Channel X Y)

abbrev Col := ↥(suppPost p K)
def col (y : Col p K) (i : X) := (compactChannel p K i).p y

/-- Merge by summing every physical column with this posterior. -/
lemma merge_sum (y : Col p K) (i : X) :
    col p K y i = ∑ z, if posterior p.mass K z = y.val then (K i).p z else 0 := by
  unfold col compactChannel
  simp only [posteriorLaw,sum_mul,ite_mul,zero_mul]
  refine sum_congr rfl fun z _ => ?_
  by_cases e : posterior p.mass K z = y.val
  · rw [if_pos e,if_pos e,post_scale p K z i,e]
  rw [if_neg e,if_neg e]

lemma col_nn (y : Col p K) (i : X) : 0 ≤ col p K y i :=
  (compactChannel p K i).nonneg y

lemma col_live (y : Col p K) : ∃ i, 0 < col p K y i := by
  by_contra! h
  have hp : 0 < mass p.mass (compactChannel p K) y := by
    rw [compact_mass]
    exact content_pos _ _ _
  exact hp.not_le (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (p.pos i).le (h i))

def u (L : ℕ) (y : Col p K) := root L (col p K y)
def l1 (L : ℕ) (y : Col p K) := ∑ i, u p K L y i
def theta (L : ℕ) (y : Col p K) (i : X) := u p K L y i / l1 p K L y
def weight (L : ℕ) (y : Col p K) := (l1 p K L y)^L
def supp (L : ℕ) := univ.image (theta p K L)
def gamma (L : ℕ) (a : X → ℝ) :=
  ∑ y, if theta p K L y = a then weight p K L y else 0
def integral (L : ℕ) (f : (X → ℝ) → ℝ) := ∑ y, weight p K L y * f (theta p K L y)

lemma u_nn (L : ℕ) (y : Col p K) (i : X) : 0 ≤ u p K L y i :=
  rpow_nonneg (col_nn _ _ _ _) _

lemma l1_pos (L : ℕ) (y : Col p K) : 0 < l1 p K L y := by
  obtain ⟨i,hi⟩ := col_live p K y
  exact sum_pos' (fun j _ => u_nn _ _ _ _ _) ⟨i,mem_univ _,rpow_pos_of_pos hi _⟩

lemma weight_pos (L : ℕ) (y : Col p K) : 0 < weight p K L y := pow_pos (l1_pos p K L y) _

lemma theta_simplex (L : ℕ) (y : Col p K) : simplex (theta p K L y) := by
  refine ⟨fun i => div_nonneg (u_nn p K L y i) (l1_pos _ _ _ _).le,?_⟩
  unfold theta
  rw [← sum_div]
  exact div_self (l1_pos p K L y).ne'

lemma reconstruct (hL : 0 < L) (y : Col p K) (i : X) :
    weight p K L y * (theta p K L y i)^L = col p K y i := by
  rw [theta,div_pow,weight,mul_div_cancel₀ _ (pow_pos (l1_pos p K L y) L).ne',u,root,
    ← rpow_mul_natCast (col_nn _ _ _ _),one_div,inv_mul_cancel₀ (by positivity),rpow_one]

theorem theta_injective (hL : 0 < L) : Function.Injective (theta p K L) := by
  intro y z he
  have hp (v : Col p K) : 0 < mass p.mass (compactChannel p K) v := by
    rw [compact_mass]
    exact content_pos _ _ _
  have hd : direction (compactChannel p K) y z := by
    refine ⟨_,div_pos (weight_pos p K L y) (weight_pos p K L z),fun i => ?_⟩
    change col p K y i = _ * col p K z i
    rw [← reconstruct p K hL,← reconstruct p K hL,he,← mul_assoc,
      div_mul_cancel₀ _ (weight_pos _ _ _ _).ne']
  have hr := (direction_iff p _ y z (hp y) (hp z)).mp hd
  rw [compact_post,compact_post] at hr
  exact Subtype.ext hr

lemma atom (hL : 0 < L) (y : Col p K) : gamma p K L (theta p K L y) = weight p K L y := by
  simp [gamma,(theta_injective p K hL).eq_iff]

theorem recover_column (hL : 0 < L) (y : Col p K) (i : X) :
    gamma p K L (theta p K L y) * theta p K L y i ^ L = (compactChannel p K i).p y := by
  rw [atom p K hL]
  exact reconstruct p K hL y i

lemma outside (L : ℕ) {a : X → ℝ} (ha : a ∉ supp p K L) : gamma p K L a = 0 :=
  sum_eq_zero fun y _ => if_neg fun he => ha (mem_image.mpr ⟨y,mem_univ _,he⟩)

lemma atom_pos_iff (hL : 0 < L) (a : X → ℝ) : 0 < gamma p K L a ↔ a ∈ supp p K L := by
  constructor
  · exact fun hg => by_contra fun ha => hg.ne' (outside p K L ha)
  · intro h
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    rw [atom p K hL]
    exact weight_pos _ _ _ _

lemma supp_bound (L : ℕ) (h : directionsLe K m) : (supp p K L).card ≤ m := by
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_coe]
  exact dir_bound p K h

lemma integral_on (L : ℕ) (S : Finset (X → ℝ)) (hs : supp p K L ⊆ S) (f : (X → ℝ) → ℝ) :
    integral p K L f = ∑ a ∈ S, gamma p K L a * f a := by
  simp only [gamma,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp [hs (mem_image_of_mem (theta p K L) (mem_univ y))]

def mono (k : X → ℕ) (a : X → ℝ) := ∏ i, a i ^ k i

theorem hell_roots (hL : 0 < L) (k : X → ℕ) (hk : ∑ i, k i = L) :
    hell K (grid L k) = ∑ y, mono k (u p K L y) := by
  rw [← hell_equiv _ _ (compact_iso p K) _ (grid_sum hL k hk) p]
  refine sum_congr rfl fun y _ => prod_congr rfl fun i _ => ?_
  rw [u,root,← rpow_mul_natCast (col_nn _ _ _ _)]
  change col p K y i ^ ((k i:ℝ)/L) = _
  congr 1
  ring

lemma monomial_scale (L : ℕ) (k : X → ℕ) (hk : ∑ i, k i = L) (y : Col p K) :
    weight p K L y * mono k (theta p K L y) = mono k (u p K L y) := by
  simp only [mono,theta,div_pow,prod_div_distrib,prod_pow_eq_pow_sum,hk]
  exact mul_div_cancel₀ _ (weight_pos p K L y).ne'

theorem hell_integral (hL : 0 < L) (k : X → ℕ) (hk : ∑ i, k i = L) :
    hell K (grid L k) = integral p K L (mono k) := by
  rw [hell_roots p K hL k hk]
  exact sum_congr rfl fun y _ => (monomial_scale p K L k hk y).symm

end Info.Rank.Rays
