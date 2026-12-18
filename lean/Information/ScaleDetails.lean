import Information.ScaleSubsets
import Information.Profiles

/-! Explicit decision and channel calculations supplementing the two chapters. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Info.Scale

theorem diagonal {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z] (A : Channel X Y) (B : Channel X Z) (x : X) :
    (times ⟨X,Y,A⟩ ⟨X,Z,B⟩).W (x,x) = (A x).prod (B x) := rfl

theorem correlations_visible :
    ∃ P : Law (Fin 2 × Fin 2),
      (∀ i, (P.map Prod.fst).p i = fair.p i) ∧
      (∀ i, (P.map Prod.snd).p i = fair.p i) ∧
      (P.p (0,1) = 0 ∧ (fair.prod fair).p (0,1) = 1/4) := by
  refine ⟨fair.map (fun i => (i,i)),?_,?_,?_⟩
  · intro i
    rw [Law.map_map]
    fin_cases i <;> norm_num [Law.map,fair]
  · intro i
    rw [Law.map_map]
    fin_cases i <;> norm_num [Law.map,fair]
  · norm_num [Law.map,Law.prod,fair,Fin.sum_univ_two,Prod.mk.injEq,Prod.ext_iff]

theorem erasure_image {R : Type} [Fintype R] {p : Law R} {f : R → Fin 3 → Fin 4}
    (h : Realizes E.W p f) (y : Fin 4) :
    1/2 ≤ avg p (fun r => if y ∈ univ.image (f r) then 1 else 0) := by
  have he : ∃ x : Fin 3, (erasure x).p y = 1/2 := by
    have hz : ∀ y : Fin 4, y = 3 ∨ ∃ x : Fin 3, y = x.castSucc := by decide
    rcases hz y with rfl|⟨x,rfl⟩
    · exact ⟨0,erasure_e 0⟩
    · exact ⟨x,erasure_i x⟩
  obtain ⟨x,hx⟩ := he
  rw [← hx]
  change (E.W x).p y ≤ _
  rw [h]
  apply sum_le_sum
  intro r _
  by_cases hr : f r x = y
  · have hm : y ∈ univ.image (f r) := mem_image.mpr ⟨x,mem_univ x,hr⟩
    simp [hr,hm]
  · simp only [if_neg hr]
    exact mul_nonneg (p.nonneg _) (by split <;> norm_num)

def returned (A B : Chan) := supplements A (times A B)
def minMember (S : Set Chan) (X : Chan) := X ∈ S ∧ ∀ Y ∈ S, Y ≤ X → X ≤ Y

theorem returned_bit (B X : Chan) :
    X ∈ returned (J 2) B ↔ tag B 2 ≤ tag X 2 := by
  rw [returned,supplements_eq]
  have h (C : Chan) := eqv_trans (times_comm (J 2) C) (times_tag C 2)
  exact ⟨fun he => (h B).2.trans (le_trans he (h X).1),
    fun he => (h B).1.trans (he.trans (h X).2)⟩

theorem returned_example (X : Chan) :
    (X ∈ returned (J 2) E ↔ sufficient X) ∧
    (minMember (returned (J 2) E) X ↔ minimal X) ∧
    (IsLeast (returned (J 2) E) X ↔ least X) := by
  have he : returned (J 2) E = {Y | sufficient Y} := Set.ext (returned_bit E)
  rw [he]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem erase_two_reports (d : Fin 2 → Fin 4) (hd : d 0 ≠ d 1) :
    ∃ e : Fin 3 → Fin 2, gain (J 2) erasePay e d = 2/3 := by
  have h : ∀ d : Fin 2 → Fin 4, d 0 ≠ d 1 → ∃ e : Fin 3 → Fin 2,
      ∑ i, units i (d (e i)) = 4 := by decide
  obtain ⟨e,he⟩ := h d hd
  have hg : gain (J 2) erasePay e d = (∑ i, (units i (d (e i)):ℝ))/6 := by
    simp [gain,avg,J,idChan,Law.pure,erasePay,ite_mul,sum_div]
  refine ⟨e,?_⟩
  rw [hg,← Nat.cast_sum,he]
  norm_num

theorem rank_law_sandwich (A : Chan) {n : ℕ} (hn : 0 < n) {K r : ℝ} (hr : 0 < r)
    (hk : r ≤ K) (j : ℕ) :
    prob A {i | ⌈(n:ℝ)*r⌉₊ ≤ i} ≤ threshold A K r n ∧
    threshold A K r n ≤ prob A {i | j ≤ i} + (2:ℝ)^((j:ℝ)-(n:ℝ)*r) := by
  rw [law_tail,law_tail,Real.rpow_sub zero_lt_two,Real.rpow_natCast,div_eq_mul_inv]
  obtain ⟨h1,h2,_⟩ := rank_four A hn hr hk (powTwo j) 1
  refine ⟨h1,?_⟩
  have hs : ((powTwo j).val:ℝ) = 2^j := by simp [powTwo]
  rw [hs] at h2
  exact (sub_le_iff_le_add.mp h2).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (sub_le_self _ one_pos.le) (frac_pos n r).le))

theorem round_bits (m : ℕ+) :
    powTwo ⌊bits m.val⌋₊ ≤ m ∧ m ≤ powTwo ⌈bits m.val⌉₊ ∧
    bits m.val - bits (powTwo ⌊bits m.val⌋₊).val < 1 ∧
    bits (powTwo ⌈bits m.val⌉₊).val - bits m.val < 1 := by
  rw [← bits_le,← bits_le,powTwo_bits,powTwo_bits]
  exact ⟨Nat.floor_le (bits_nonneg m),Nat.le_ceil _,
    by linarith [Nat.lt_floor_add_one (bits m.val)],by linarith [Nat.ceil_lt_add_one (bits_nonneg m)]⟩

end Info.Scale
