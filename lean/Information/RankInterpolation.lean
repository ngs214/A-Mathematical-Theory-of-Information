import Mathlib.Data.Fintype.Perm
import Information.RankStrict
import Mathlib.Topology.Order.IntermediateValue

/-! Finite interpolation. The objective is a minimum of finitely many linear
    forms, including at a collapsed endpoint. Only positive mixtures are used
    as actual laws on the original auxiliary alphabet. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y] {r : ℝ}
abbrev Perms (I : Type) [Fintype I] := I ≃ Fin (Fintype.card I)

def optimum (w : I → ℝ) (f : ℝ → ℝ) : ℝ :=
  univ.inf' ⟨Fintype.equivFin I, mem_univ _⟩ (fun e : Perms I => ∑ i, w i * f (idx (e i)))

def Increasing (f : ℝ → ℝ) := ∀ u v : ℝ, 0 < u → u ≤ v → f u ≤ f v

lemma opt_eq (a : Law I) {f : ℝ → ℝ} (hf : Increasing f) :
    optimum a.mass f = a.mean (fun i => f (G a i)) := by
  refine le_antisymm (inf'_le _ (mem_univ (sort a.mass).ord)) ?_
  apply le_inf'
  intro e _
  exact rank_min a (sort _) e f hf

lemma opt_cont (w : ℝ → I → ℝ) (f : ℝ → ℝ) (hw : ∀ i, Continuous (fun t => w t i)) :
    Continuous (fun t => optimum (w t) f) := by
  unfold optimum
  apply Continuous.finset_inf'_apply
  intro e _
  exact continuous_finset_sum _ fun i _ => (hw i).mul continuous_const

def line (b : Law J) (t : ℝ) (j : J) := t * b j + (1-t) * (if j = winner b then 1 else 0)

def mixture (b : Law J) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : Law J where
  mass := line b t
  pos j := add_pos_of_pos_of_nonneg (mul_pos ht (b.pos j))
    (mul_nonneg (sub_nonneg.mpr ht') (by split <;> norm_num))
  total := by simp [line, sum_add_distrib, ← mul_sum, b.total]

lemma line_cont (b : Law J) (j : J) : Continuous (fun t => line b t j) :=
  (continuous_id.mul continuous_const).add ((continuous_const.sub continuous_id).mul continuous_const)

def optPair (a : Law I) (b : Law J) (f : ℝ → ℝ) (t : ℝ) :=
  optimum (fun x : I × J => a x.1 * line b t x.2) f

lemma opt_le (w : I → ℝ) (e : Perms I) (f : ℝ → ℝ) :
    optimum w f ≤ ∑ i, w i * f (idx (e i)) :=
  inf'_le _ (mem_univ e)

lemma optPair_zero (a : Law I) (b : Law J) (f : ℝ → ℝ) :
    optPair a b f 0 ≤ a.mean (fun i => f (G a i)) := by
  let e := relabel (Equiv.prodComm I J) (rowOrder b a)
  unfold optPair
  apply le_trans (opt_le _ e f)
  apply le_of_eq
  rw [Fintype.sum_prod_type]
  simp [line, mul_ite, ite_mul, Law.mean, e, relabel_idx, rowOrder_winner]

lemma opt_zero (b : Law J) {f : ℝ → ℝ} (hf : Increasing f) :
    f 1 ≤ optimum (line b 0) f := by
  apply le_inf'
  intro e _
  simp [line, ite_mul]
  exact hf _ _ one_pos (by unfold idx; simp)

variable {F : Y → Type} [∀ y, Fintype (F y)] (P : Law Y) (A : ∀ y, Law (F y))

def objective (b : Law J) (f : ℝ → ℝ) (k c t : ℝ) :=
  P.mean (fun y => optPair (A y) b f t) - k * optimum (line b t) f - c

def cmp (b : Law J) (f : ℝ → ℝ) (k c : ℝ) :=
  P.mean (fun y => ((A y).pair b).mean (fun z => f (G ((A y).pair b) z))) -
    k * b.mean (fun j => f (G b j)) - c

lemma obj_eq (b b' : Law J) {f : ℝ → ℝ} (hf : Increasing f) (k c t : ℝ)
    (he : line b t = b'.mass) : objective P A b f k c t = cmp P A b' f k c := by
  unfold objective optPair cmp
  rw [he, opt_eq b' hf]
  congr 2
  exact congrArg P.mean (funext fun y => opt_eq ((A y).pair b') hf)

theorem interpolate (b : Law J) {f : ℝ → ℝ} (hf : Increasing f) {k c : ℝ} (hk : 0 ≤ k)
    (lo : P.mean (fun y => (A y).mean (fun i => f (G (A y) i))) - k*f 1 - c < 0)
    (hi : 0 ≤ cmp P A b f k c) : ∃ b' : Law J, cmp P A b' f k c = 0 := by
  have h0 : objective P A b f k c 0 < 0 := by
    unfold objective
    exact lt_of_le_of_lt (sub_le_sub (sub_le_sub (P.mean_mono (fun y =>
      optPair_zero (A y) b f)) (mul_le_mul_of_nonneg_left (opt_zero b hf) hk)) (le_refl c)) lo
  have h1 : 0 ≤ objective P A b f k c 1 := by
    rw [obj_eq P A b b hf k c 1 (by funext j; simp [line])]
    exact hi
  have hc : Continuous (objective P A b f k c) := by
    refine Continuous.sub (Continuous.sub ?_ (continuous_const.mul (opt_cont _ _ (line_cont b)))) continuous_const
    exact continuous_finset_sum _ fun y _ => continuous_const.mul
      (opt_cont _ _ (fun x => continuous_const.mul (line_cont b x.2)))
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn ⟨h0.le,h1⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by intro e; subst t; exact h0.ne he)
  exact ⟨mixture b t ht0 ht.2, (obj_eq P A b _ hf k c t rfl).symm.trans he⟩

end Info.Rank
