import Information.PairRecord
noncomputable section
open Finset
open scoped Classical
namespace Info.Mark
open Block
variable {I Y : Type} [Fintype I] [Fintype Y] [Nonempty I]
def pairReward (x y : Pair4) := if x = y then (1:ℝ)/6 else 0
def announced (E : Pair4) : Fin 2 := if 0 ∈ E.val then 1 else 0

def Flat (A : Channel I Y) (e : Pair4 → I) (c : ℝ) :=
  0 < c ∧ Fintype.card Y * c = 2 ∧ (∀ i y, (A i).p y ≤ c) ∧
  ∀ y, ∃ T : Finset Pair4, T.card = 3 ∧ ∀ E, (A (e E)).p y = if E ∈ T then c else 0

theorem both_flat : Flat four id (1/2) ∧ Flat bit announced 1 := by
  constructor
  · refine ⟨by norm_num,by norm_num [Point],fun i j => ?_,fun y => ?_⟩
    · simp [four];split <;> norm_num
    refine ⟨univ.filter fun E : Pair4 => y ∈ E.val,?_,fun E => by simp [four]⟩
    exact (show ∀ y, (univ.filter fun E : Pair4 => y ∈ E.val).card = 3 by decide) y
  refine ⟨one_pos,by norm_num,fun i j => ?_,fun y => ?_⟩
  · simp [bit,idChan,Law.pure];split <;> norm_num
  exact ⟨univ.filter fun E => announced E = y,
    (show ∀ y, (univ.filter fun E => announced E = y).card = 3 by decide) y,
    fun E => by simp [bit,idChan,Law.pure]⟩

theorem flat_success {A : Channel I Y} {e : Pair4 → I} {c : ℝ} (h : Flat A e c) :
    H A pairReward = 1/3 := by
  have dot_eq (a : Pair4 → I) (d : Y → Pair4) :
      dot pairReward (play A (a,d)) = (∑ y, (A (a (d y))).p y) / 6 := by
    unfold play
    rw [dot_map,dot,sum_comm,sum_div]
    apply sum_congr rfl
    intro y _
    simp [pairReward,ite_mul,div_eq_mul_inv,mul_comm]
  apply eq_H
  · intro a d
    rw [dot_eq]
    have ht := sum_le_sum (s:=univ) (fun y _ => h.2.2.1 (a (d y)) y)
    rw [sum_const,card_univ,nsmul_eq_mul,h.2.1] at ht
    linarith
  have hw (y : Y) : ∃ x, (A (e x)).p y = c := by
    obtain ⟨T,hT,he⟩ := h.2.2.2 y
    obtain ⟨x,hx⟩ := card_pos.mp (hT.symm ▸ (by decide : 0 < 3) : 0 < T.card)
    exact ⟨x,(he x).trans (if_pos hx)⟩
  choose d hd using hw
  refine ⟨e,d,?_⟩
  rw [dot_eq]
  simp only [hd,sum_const,card_univ,nsmul_eq_mul,h.2.1]
  norm_num

theorem posterior_three {A : Channel I Y} {e : Pair4 → I} {c : ℝ} (h : Flat A e c) (y : Y) :
    ∃ T : Finset Pair4, T.card = 3 ∧
      (∀ E, (A (e E)).p y / (∑ x, (A (e x)).p y) = if E ∈ T then 1/3 else 0) ∧
      ∀ L : ℕ, IsGreatest {p : ℝ | ∃ U : Finset Pair4, U.card ≤ L ∧
        p = (∑ E ∈ U, (A (e E)).p y)/(∑ x, (A (e x)).p y)} (min 1 (L/3:ℝ)) := by
  obtain ⟨T,hT,he⟩ := h.2.2.2 y
  have hc := h.1
  have ht : (∑ x, (A (e x)).p y) = 3*c := by
    simp only [he,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hT,nsmul_eq_mul]
    norm_num
  refine ⟨T,hT,?_,?_⟩
  · intro E
    rw [ht,he]
    split <;> field_simp <;> ring
  intro L
  have eq (U : Finset Pair4) :
      (∑ E ∈ U, (A (e E)).p y)/(∑ x, (A (e x)).p y) = ((U ∩ T).card:ℝ)/3 := by
    rw [ht]
    simp only [he,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
    field_simp
    ring
  constructor
  · obtain ⟨U,hu,hU⟩ := exists_subset_card_eq
      (show min 3 L ≤ T.card by rw [hT];exact min_le_left _ _)
    refine ⟨U,hU.le.trans (min_le_right _ _),?_⟩
    rw [eq,inter_eq_left.mpr hu,hU,Nat.cast_min]
    rw [← min_div_div_right (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  rintro _ ⟨U,hu,rfl⟩
  rw [eq]
  have h1 : (U ∩ T).card ≤ 3 := (card_le_card inter_subset_right).trans hT.le
  have h2 := (card_le_card (inter_subset_left (s₁:=U) (s₂:=T))).trans hu
  exact le_min ((div_le_one (by norm_num)).mpr (by exact_mod_cast h1))
    (div_le_div_of_nonneg_right (by exact_mod_cast h2) (by norm_num))

theorem mark_sim_error (x : Pair4) : TV (four x) (protocol x) = 1/6 := by
  rw [tv_common,common]
  have hh (i : Point) : min ((four x).p i) (1*(protocol x).p i) =
      if i ∈ x.val then 5/12 else 0 := by
    rw [protocol_law]
    by_cases hi : i ∈ x.val <;> norm_num [four,hi]
  simp only [hh,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,x.property,nsmul_eq_mul]
  norm_num
end Info.Mark
