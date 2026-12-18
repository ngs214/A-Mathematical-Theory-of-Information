import Information.Mark
noncomputable section
open Finset
open scoped Classical
namespace Info.Mark
variable {U : Type} [Fintype U]
theorem collision (d : Point → U) (hd : ¬ Function.Injective d) :
    Sim bit (groupOut four d) := by
  unfold Function.Injective at hd
  push_neg at hd
  obtain ⟨a,b,h,ne⟩ := hd
  let H : Pair4 := ⟨univ \ {a,b},by
    rw [card_sdiff (subset_univ _),card_univ,card_pair ne]
    decide⟩
  have hc (y : Point) (hy : y ∉ H.val) : d y = d a := by
    simp only [H,mem_sdiff,mem_univ,true_and,not_not,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl <;> simp_all
  let e (y : Point) (E : Pair4) : Fin 2 := if y ∈ E.val then 1 else 0
  let g (y : Point) (c : Fin 2) := if c = 1 then d y else d a
  refine ⟨Point,inferInstance,four H,e,g,?_⟩
  intro E u
  let δ : ℝ := if d a = u then 1 else 0
  have hs : (∑ i, (four E).p i * δ) = ∑ i, (four H).p i * δ := by
    rw [← sum_mul,← sum_mul,Law.total,Law.total]
  apply (show Function.Injective (fun x : ℝ => x - (∑ i, (four E).p i * δ)) from fun _ _ h => sub_left_inj.mp h)
  change (∑ i, if d i = u then (four E).p i else 0) - (∑ i, (four E).p i * δ) =
    _ - (∑ i, (four E).p i * δ)
  conv_rhs => rhs;rw [hs]
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have he : ((bit (e i E)).map (g i)).p u = if g i (e i E) = u then (1:ℝ) else 0 := by
    have hi : e i E = 0 ∨ e i E = 1 := by unfold e;split <;> simp
    rcases hi with he|he <;> simp [bit,idChan,Law.map,Law.pure,he]
  rw [he]
  by_cases hi : i ∈ H.val
  · by_cases hi' : i ∈ E.val <;> simp [g,e,hi',four,hi,δ] <;> split_ifs <;> norm_num
  simp [hc i hi,four,hi,δ]

theorem grouped (d : Point → U) (hu : Fintype.card U ≤ 3) : Sim bit (groupOut four d) :=
  collision d fun h => (show ¬ 4 ≤ 3 by decide)
    (by simpa [Point] using (Fintype.card_le_of_injective d h).trans hu)

theorem answer_limit (U : Type) [Fintype U] [Nonempty U] :
    restricted U 1 bit four = if Fintype.card U ≤ 3 then 0 else 1/6 := by
  split
  next hu =>
    apply le_antisymm _ (restrict_nn _ _ _ _)
    letI : DecidableEq Point := fun x y => Classical.propDecidable (x=y)
    unfold restricted
    apply peak_le
    intro d
    exact ((loss_zero _ _).mpr (grouped d hu)).le
  next hu =>
    have he : Fintype.card Point ≤ Fintype.card U := by simp [Point];omega
    exact (restrict_full 1 zero_le_one _ _ he).trans bit_loss

theorem three_answers {X : Type} [Fintype X] [Nonempty X] [Nonempty U]
    (F : X → U → ℝ) (hu : Fintype.card U ≤ 3) : H bit F = H four F := by
  apply le_antisymm
  · obtain ⟨C,h,he⟩ := H_attain bit F
    exact he.le.trans (through F (sim_trans transmit h))
  letI : DecidableEq Point := fun x y => Classical.propDecidable (x=y)
  unfold H
  apply peak_le
  rintro ⟨e,d⟩
  have hs : Sim bit (fun i => groupOut four d (e i)) := by
    apply sim_trans (grouped d hu)
    apply sim_pure e id
    intro i u
    simp [Law.map]
  exact through F hs
end Info.Mark
