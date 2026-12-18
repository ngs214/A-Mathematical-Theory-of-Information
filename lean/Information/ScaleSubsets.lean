import Information.ScaleBinomial

/-! Uniform truncation on all a-subsets of a random image, operations.tex:250–256. -/
noncomputable section
open Finset
open scoped Classical
namespace Info.Scale
variable {M n : ℕ+}

theorem subset_inclusion [Nonempty (choices M n.val)] (x : Fin M) :
    ∑ d : choices M n.val, (if x ∈ d.val then (Info.uniform _).p d else 0) =
      (n.val:ℝ)/M.val := by
  let p := Info.uniform (choices M n.val)
  let v (i : Fin M) := ∑ d : choices M n.val, if i ∈ d.val then p.p d else 0
  have hv (i : Fin M) : v i = v x := by
    let e := Equiv.swap x i
    have h : e x = i := Equiv.swap_apply_left _ _
    unfold v
    rw [← Equiv.sum_comp (choosePerm (L:=n.val) e)]
    apply sum_congr rfl
    intro d _
    have he : i ∈ (choosePerm e d).val ↔ x ∈ d.val := h ▸ choice_mem e x d
    simp [he,p,Info.uniform]
  have hs : (∑ i, v i) = n.val := by
    unfold v
    rw [sum_comm]
    calc
      _ = ∑ d, (n.val:ℝ)*p.p d := by
        apply sum_congr rfl
        intro d _
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,d.property]
      _ = _ := by rw [← mul_sum,p.total,mul_one]
  simp_rw [hv] at hs
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] at hs
  exact (eq_div_iff (Nat.cast_pos.mpr M.pos).ne').mpr hs

theorem subset_truncate (A : Chan) (f : A.X → A.Y) (n : ℕ+) (h : n.val ≤ size f) :
    ∃ C : Channel A.X A.Y, Sim (J n).W C ∧
      ∀ x, (C x).p (f x) = (n.val:ℝ) / rank f := by
  let M : ℕ+ := ⟨size f,n.pos.trans_le h⟩
  let S := univ.image f
  let e : ↥S ≃ Fin M := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];rfl)
  let idx (x : A.X) := e ⟨f x,mem_image_of_mem _ (mem_univ _)⟩
  haveI : Nonempty (choices M n.val) := choice_exists h
  let p := Info.uniform (choices M n.val)
  let code (d : choices M n.val) : ↥d.val ≃ Fin n := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_coe,d.property])
  let encode (d : choices M n.val) (x : A.X) :=
    if h : idx x ∈ d.val then code d ⟨idx x,h⟩ else 0
  let decode (d : choices M n.val) (k : Fin n) := (e.symm ((code d).symm k).val).val
  let C (x : A.X) := p.map (fun d => decode d (encode d x))
  refine ⟨C,?_,?_⟩
  · change Sim (idChan (Fin n)) C
    refine ⟨choices M n.val,_,p,encode,decode,fun x y => ?_⟩
    simp only [map_id]
    simp [C,Law.map,mul_ite]
  intro x
  have hh (d : choices M n.val) : decode d (encode d x) = f x ↔ idx x ∈ d.val := by
    constructor
    · intro hd
      have he : e.symm ((code d).symm (encode d x)).val =
          (⟨f x,mem_image_of_mem _ (mem_univ _)⟩:↥S) := Subtype.ext hd
      have hk : ((code d).symm (encode d x)).val = idx x := e.symm_apply_eq.mp he
      rw [← hk]
      exact Subtype.property _
    · intro hx
      simp [encode,decode,hx,idx]
  change _ = (n.val:ℝ) / M.val
  rw [← subset_inclusion (n:=n) (idx x)]
  simp only [C,Law.map,hh,p]

end Info.Scale
