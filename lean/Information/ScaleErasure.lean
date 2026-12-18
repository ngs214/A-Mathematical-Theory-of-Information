import Information.ScaleShannon

noncomputable section
open Finset Real Filter Topology Sum
open scoped Classical
namespace Info.Scale

def erasing (m : ℕ+) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : Chan where
  X := Fin m
  Y := Fin m ⊕ Unit
  W i :=
    ⟨Sum.elim (fun j => if i = j then u else 0) (fun _ => 1-u),by
      rintro (j|j)
      · dsimp; split <;> simp [hu.1]
      · exact sub_nonneg.mpr hu.2,by
      simp [Fintype.sum_sum_type]⟩

variable (m : ℕ+) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
@[simp] theorem reveals (i j : Fin m) :
    ((erasing m u hu).W i).p (inl j) = if i = j then u else 0 := rfl
@[simp] theorem erases (i : Fin m) :
    ((erasing m u hu).W i).p (inr ()) = 1-u := rfl

theorem erasing_success : u ≤ pm (erasing m u hu) m := by
  let d : Fin m ⊕ Unit → Fin m := Sum.elim id (fun _ => 0)
  apply le_trans _ ((pm_best _ _).2 id d)
  rw [hit,le_div_iff₀ (Nat.cast_pos.mpr m.pos)]
  change _ ≤ ∑ y : Fin m ⊕ Unit, ((erasing m u hu).W (d y)).p y
  simp [Fintype.sum_sum_type,d]
  linarith [hu.2]

theorem erasing_sim : simErr (erasing m u hu) 1 ≤ u := by
  let C : Channel (Fin m) (Fin m ⊕ Unit) := fun _ => Law.pure (inr ())
  have hs : Sim (J 1).W C := by
    apply sim_pure (fun _ => (0 : Fin (1:ℕ+))) (fun _ => inr ())
    intro i y
    change _ = ((idChan _ _).map _).p _
    rw [map_id]
    rfl
  apply ((loss_game _ _ _).2.1 C hs).trans
  rw [worst_tv]
  apply peak_le
  intro i
  rw [tv_common]
  change 1 - ∑ y : Fin m ⊕ Unit, min (((erasing m u hu).W i).p y)
    (1*(C i).p y) ≤ u
  rw [sub_le_comm]
  apply le_trans _ (single_le_sum (f:=fun y : Fin m ⊕ Unit =>
    min (((erasing m u hu).W i).p y) (1*(C i).p y))
    (fun y _ => le_min (Law.nonneg _ _) (mul_nonneg zero_le_one (Law.nonneg _ _)))
    (mem_univ (inr ())))
  dsimp only
  rw [erases,le_min_iff]
  simp [C,Law.pure,hu.1]

theorem erasing_psi (P : Law (Fin m)) {p : ℝ} (hp : 0 < p) :
    Psi (erasing m u hu) P p = u * Psi (J m) P p + (1-u) := by
  rw [psi_ref _ hp]
  change (∑ y : Fin m ⊕ Unit,
    (∑ i : Fin m, P.p i * (((erasing m u hu).W i).p y)^p)^(1/p)) = _
  rw [Fintype.sum_sum_type,mul_sum]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro i _
    rw [sum_eq_single i]
    · simp only [reveals,if_true,mul_rpow (P.nonneg i) (rpow_nonneg hu.1 p),one_div,
        rpow_rpow_inv hu.1 hp.ne']
      rw [mul_comm]
    · intro j _ hj
      simp [hj,zero_rpow hp.ne']
    · simp
  · simp [← sum_mul,P.total,rpow_rpow_inv (sub_nonneg.mpr hu.2) hp.ne']

theorem erasing_capacity {p : ℝ} (hp : 1 < p) :
    Dp (erasing m u hu) p ^ (1-1/p) = 1+u*((m.val:ℝ)^(1-1/p)-1) := by
  have h := zero_lt_one.trans hp
  obtain ⟨Q,hQ⟩ := at_Dp (erasing m u hu) h hp.ne'
  obtain ⟨P,hP⟩ := at_Dp (J m) h hp.ne'
  rw [Dp_ref _ h] at hP
  have h1 := (psi_extreme (erasing m u hu) P h hp.ne').1 hp
  rw [erasing_psi _ hu _ h,hP] at h1
  have h2 := (psi_extreme (J m) Q h hp.ne').1 hp
  rw [Dp_ref _ h] at h2
  rw [erasing_psi _ hu _ h] at hQ
  linarith [mul_le_mul_of_nonneg_left h2 hu.1]

theorem erasing_rank (h : 0 < u) (i : Fin m) :
    G (erasing m u hu) (M:=m) id i (inl i) = 1 := by
  let w := col (erasing m u hu) (M:=m) id (inl i)
  have he : ord w i = 0 := by
    let j := (ord w).symm 0
    have hj : ord w j = 0 := by simp [j]
    have hl := ord_anti w (show ord w j ≤ ord w i from hj.le.trans (Fin.le_def.mpr (Nat.zero_le _)))
    by_cases he : j = i
    · exact he ▸ hj
    simp only [w,col,id_eq,reveals,if_true,if_neg he] at hl
    exact (not_le_of_gt h hl).elim
  change (ord w i).val + 1 = 1
  rw [he]; rfl

end Info.Scale
