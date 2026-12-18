import Information.RankBranch

/-! T7(ii). Two experiments are obtained by retaining opposite parity
    classes of subsets. A common flip couples their restrictions to each
    proper subset of states. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables
open scoped Classical Topology
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

abbrev Bits (X : Type) := X → Bool
def toggle (j : X) (v : Bits X) : Bits X := fun i => if i = j then !(v i) else v i

omit [Fintype X] in
lemma toggle_invol (j : X) : Function.Involutive (toggle j) := by
  intro v
  ext i
  by_cases h : i = j <;> simp [toggle,h]

def phase (v : Bits X) : ℝ := ∏ i, if v i then (1:ℝ) else -1

lemma phase_abs (v : Bits X) : |phase v| = 1 := by
  rw [phase,Finset.abs_prod]
  exact prod_eq_one fun i _ => by split <;> norm_num

lemma phase_flip (v : Bits X) (j : X) : phase (toggle j v) = -phase v := by
  rw [phase,phase,← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase univ
    (fun i => if v i then (1:ℝ) else -1) (mem_univ j)]
  have he : ∏ i ∈ univ.erase j, (if toggle j v i then (1:ℝ) else -1) =
      ∏ i ∈ univ.erase j, (if v i then (1:ℝ) else -1) :=
    prod_congr rfl (fun i hi => by simp [toggle,(mem_erase.mp hi).1])
  rw [he,← neg_mul]
  congr 1
  cases hv : v j <;> simp [toggle,hv]

def wt (i : X) (v : Bits X) : ℝ := if v i then 1 else 0
def divisor (i : X) := ∑ v : Bits X, wt i v
def signedWt (s : Bool) (i : X) (v : Bits X) :=
  wt i v * (1 + (if s then phase v else -phase v))

omit [Fintype X] in
lemma wt_nonneg (i : X) (v : Bits X) : 0 ≤ wt i v := by unfold wt; split <;> norm_num

lemma divisor_pos (i : X) : 0 < divisor i :=
  sum_pos' (fun v _ => wt_nonneg i v) ⟨fun _ => true,mem_univ _,by simp [wt]⟩

lemma signed_nonneg (s : Bool) (i : X) (v : Bits X) : 0 ≤ signedWt s i v := by
  have hh := abs_le.mp (phase_abs v).le
  exact mul_nonneg (wt_nonneg i v) (by split <;> linarith)

lemma signed_flip (s : Bool) (i j : X) (h : i ≠ j) (v : Bits X) :
    signedWt s i (toggle j v) = signedWt (!s) i v := by
  unfold signedWt
  rw [phase_flip]
  cases s <;> simp [wt,toggle,h]

lemma signed_total [Nontrivial X] (s : Bool) (i : X) :
    ∑ v, signedWt s i v = divisor i := by
  obtain ⟨j,hj⟩ := exists_ne i
  let e := (toggle_invol j).toPerm
  have he : ∑ v, signedWt (!s) i v = ∑ v, signedWt s i v := by
    rw [← Equiv.sum_comp e (signedWt s i)]
    exact sum_congr rfl fun v _ => (signed_flip _ _ _ hj.symm v).symm
  have h : (∑ v, signedWt (!s) i v) + (∑ v, signedWt s i v) = 2 * divisor i := by
    rw [← sum_add_distrib, divisor, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    cases s <;> simp [signedWt] <;> ring
  linarith

def parity [Nontrivial X] (s : Bool) : Channel X (Bits X) := fun i =>
  ⟨fun v => signedWt s i v / divisor i,
    fun v => div_nonneg (signed_nonneg _ _ _) (divisor_pos i).le,
    by rw [← sum_div,signed_total,div_self (divisor_pos i).ne']⟩

lemma parity_pos [Nontrivial X] : positiveColumn (parity (X:=X) true) := by
  refine ⟨fun _ => true,fun i => div_pos ?_ (divisor_pos i)⟩
  norm_num [signedWt,wt,phase]

lemma parity_neg [Nontrivial X] : ¬positiveColumn (parity (X:=X) false) := by
  rintro ⟨v,hv⟩
  have he : v = fun _ => true := by
    funext i
    have h := hv i
    cases h' : v i
    · simp [parity,signedWt,wt,h'] at h
    · rfl
  subst v
  have h := hv (Classical.arbitrary X)
  simp [parity,signedWt,wt,phase] at h

lemma parity_local [Nontrivial X] (s : Bool) (S : Set X) (j : X) (hj : j ∉ S) :
    Supplies S (parity s) (parity (!s)) := by
  refine ⟨fun v => Info.Law.pure (toggle j v),fun i hi w => ?_⟩
  have ht (v : Bits X) : toggle j v = w ↔ v = toggle j w :=
    (toggle_invol j).eq_iff
  have hi' : i ≠ j := fun h => hj (h ▸ hi)
  simp [Info.Law.pure,ht,mul_ite,parity,signed_flip s i j hi']

end Info.Rank
