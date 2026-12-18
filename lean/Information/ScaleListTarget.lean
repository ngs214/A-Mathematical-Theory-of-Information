import Information.ScaleExamples

noncomputable section
open Finset Sum
open scoped Classical
namespace Info.Scale

abbrev choices (M : ℕ+) (L : ℕ) := {d : Finset (Fin M) // d.card = L}
variable {M : ℕ+} {L : ℕ}

theorem choice_exists (hL : L ≤ M.val) : Nonempty (choices M L) := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s:=(univ:Finset (Fin M))) (n:=L) (by simpa using hL)
  exact ⟨s,hs⟩

def choosePerm (σ : Equiv.Perm (Fin M)) : Equiv.Perm (choices M L) where
  toFun d := ⟨d.val.map σ.toEmbedding,by rw [card_map,d.property]⟩
  invFun d := ⟨d.val.map σ.symm.toEmbedding,by rw [card_map,d.property]⟩
  left_inv d := by ext; simp [mem_map_equiv]
  right_inv d := by ext; simp [mem_map_equiv]

theorem choice_mem (σ : Equiv.Perm (Fin M)) (x : Fin M) (d : choices M L) :
    σ x ∈ (choosePerm σ d).val ↔ x ∈ d.val := by
  change σ x ∈ d.val.map σ.toEmbedding ↔ _
  rw [mem_map_equiv,Equiv.symm_apply_apply]

theorem choice_orbit (x y : Fin M) (d e : choices M L) (hx : x ∈ d.val) (hy : y ∈ e.val) :
    ∃ σ : Equiv.Perm (Fin M), σ x = y ∧ choosePerm σ d = e := by
  let P := fun i => i ∈ d.val
  let Q := fun i => i ∈ e.val
  have h : Fintype.card (Subtype P) = Fintype.card (Subtype Q) := by
    rw [Fintype.card_coe,Fintype.card_coe,d.property,e.property]
  let f := Fintype.equivOfCardEq h
  let g : {i // ¬ P i} ≃ {i // ¬ Q i} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,h])
  let f' := f.trans (Equiv.swap (f ⟨x,hx⟩) (⟨y,hy⟩:Subtype Q))
  let σ := (Equiv.sumCompl P).symm.trans ((Equiv.sumCongr f' g).trans (Equiv.sumCompl Q))
  have he (i : Fin M) (hi : P i) : σ i = (f' ⟨i,hi⟩).val := by
    have hh : (Equiv.sumCompl P).symm i = inl ⟨i,hi⟩ :=
      (Equiv.sumCompl P).symm_apply_eq.mpr rfl
    simp [σ,hh]
  refine ⟨σ,by rw [he x hx];simp [f'],Subtype.ext ?_⟩
  apply eq_of_subset_of_card_le _ (by rw [e.property,(choosePerm σ d).property])
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  change σ j ∈ e.val
  rw [he _ hj]
  exact (f' ⟨j,hj⟩).property

def choiceCount (L : ℕ) (x : Fin M) : ℝ :=
  ∑ d : choices M L, if x ∈ d.val then (1:ℝ) else 0

theorem choiceCount_pos (hl : 0 < L) (hL : L ≤ M.val) (x : Fin M) : 0 < choiceCount L x := by
  obtain ⟨s,hs,he⟩ := exists_superset_card_eq (s:={x}) (n:=L) (by simpa using hl)
    (by simpa using hL)
  have hx := singleton_subset_iff.mp hs
  apply sum_pos' (fun _ _ => by split <;> norm_num)
  exact ⟨⟨s,he⟩,mem_univ _,by simp [hx]⟩

def listChannel (M : ℕ+) (L : ℕ) (hl : 0 < L) (hL : L ≤ M.val) :
    Channel (Fin M) (choices M L) := fun x =>
  ⟨fun d => if x ∈ d.val then (1:ℝ)/choiceCount L x else 0,fun d => by
    dsimp only;split
    · exact (one_div_pos.mpr (choiceCount_pos hl hL x)).le
    · exact le_rfl,by
    simpa only [choiceCount,sum_div,ite_div,zero_div] using div_self (choiceCount_pos hl hL x).ne'⟩

variable (hl : 0 < L) (hL : L ≤ M.val)
theorem list_support (x : Fin M) (d : choices M L) :
    0 < (listChannel M L hl hL x).p d ↔ x ∈ d.val := by
  by_cases h : x ∈ d.val <;> simp [listChannel,h,choiceCount_pos hl hL x]

def listSymmetry : Symmetry (listChannel M L hl hL) (Equiv.Perm (Fin M)) where
  row σ := σ
  col σ := choosePerm σ
  rows _ _ _ := rfl
  cols σ τ d := by
    apply Subtype.ext
    change d.val.map (σ*τ).toEmbedding =
      (d.val.map τ.toEmbedding).map σ.toEmbedding
    rw [Finset.map_map]
    rfl
  preserve σ x d := by
    have he : choiceCount L (σ x) = choiceCount L x := by
      unfold choiceCount
      rw [← Equiv.sum_comp (choosePerm (L:=L) σ)]
      simp [choice_mem]
    simp [listChannel,choice_mem,he]
  orbit x d y e hx hy := choice_orbit x y d e
    ((list_support _ _ _ _).mp hx) ((list_support _ _ _ _).mp hy)

variable (A : Chan)
theorem inclusion_reward (e : Fin M → A.X) (d : A.Y → choices M L) :
    gain A (Symmetry.supportReward (listChannel M L hl hL)) e d =
    listHit A e (fun y => (d y).val) := by
  unfold gain listHit avg
  rw [sum_comm,Finset.sum_div]
  apply sum_congr rfl
  intro y _
  simp only [avg,Function.comp_apply,Symmetry.supportReward,list_support,Info.uniform,
    Fintype.card_fin,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,
    col,div_eq_mul_inv]

theorem list_target {t : ℝ} (ht : 0 < t) :
    overlap t A.W (listChannel M L hl hL) = min 1 (t * lists A M L) := by
  letI := choice_exists hL
  rw [(listSymmetry hl hL).orbit_overlap _ _ ht]
  apply congrArg (fun x : ℝ => min 1 (t*x))
  change value _ _ = _
  apply le_antisymm
  · obtain ⟨e,d,he⟩ := achieve A (Symmetry.supportReward (listChannel M L hl hL))
    rw [he,inclusion_reward]
    exact (lists_best _ _ _).2 _ _ (fun y => (d y).property.le)
  · obtain ⟨e,he⟩ := (lists_best A M L).1
    let d (y : A.Y) : choices M L :=
      ⟨keep A e L y,(first_card _ _).trans (min_eq_left hL)⟩
    rw [he]
    exact (inclusion_reward hl hL A e d).ge.trans (gain_le _ _ _ _)

theorem list_endpoints (M : ℕ+) : lists A M 0 = 0 ∧ lists A M M.val = 1 ∧
    lists A M 1 = pm A M := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨e,he⟩ := (lists_best A M 0).1
    rw [he];simp [listHit,keep,first]
  · obtain ⟨e,he⟩ := (lists_best A M M.val).1
    have hh (y : A.Y) : keep A e M.val y = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by
        simp [keep,first_card])
    rw [he,listHit]
    simp only [hh,col]
    rw [sum_comm]
    simp [Law.total,M.pos.ne']
  · obtain ⟨e,he⟩ := (lists_best A M 1).1
    obtain ⟨f,d,hf⟩ := (pm_best A M).1
    apply le_antisymm
    · have hh (y : A.Y) : ∃ i, keep A e 1 y = {i} := card_eq_one.mp
        ((first_card _ _).trans (min_eq_left M.pos))
      choose g hg using hh
      rw [he,listHit]
      simp_rw [hg,sum_singleton]
      exact (pm_best _ _).2 e g
    · rw [hf]
      apply le_trans _ ((lists_best A M 1).2 f (fun y => {d y}) (by simp))
      simp [listHit,hit,col]

end Info.Scale
