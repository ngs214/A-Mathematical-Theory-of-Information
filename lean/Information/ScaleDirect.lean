import Information.ScaleProduct

noncomputable section
open Finset Real Filter Topology Sum
open scoped Classical
namespace Info.Scale

variable {p t u a b : ℝ}

theorem mix_two (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (he : t + u = 1) :
    ByOrder p (t^(1/p)*a^(1-1/p)+u^(1/p)*b^(1-1/p)) ((a+b)^(1-1/p)) := by
  let D : Bool → ℝ := fun i => if i then a else b
  let x : Bool → ℝ := fun i => if i then t else u
  have h := mix_opt hp D x (by intro i; cases i <;> simp [D,ha,hb])
    (by intro i; cases i <;> simp [x,ht,hu])
    (by simpa [Fintype.sum_bool,x,add_comm] using he)
    (by simpa [Fintype.sum_bool,D,add_comm] using add_pos ha hb)
  simpa [x,D,Fintype.sum_bool,add_comm] using h

variable (A B : Chan)

theorem sum_expr (P : Law (plus A B).X) (hp : 0 < p) :
    Psi (plus A B) P p =
      (∑ y, (∑ i, P.p (inl i) * (A.W i).p y ^ p)^(1/p)) +
      (∑ y, (∑ j, P.p (inr j) * (B.W j).p y ^ p)^(1/p)) := by
  change (∑ y : A.Y ⊕ B.Y,
    (∑ i : A.X ⊕ B.X, P.p i * ((plus A B).W i).p y ^ p)^(1/p)) = _
  simp only [Fintype.sum_sum_type,ll,lr,rl,rr,zero_rpow hp.ne',mul_zero,sum_const_zero,
    add_zero,zero_add]

theorem sum_realize (P : Law A.X) (Q : Law B.X)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (he : t+u = 1) (hp : 0 < p) :
    ∃ R, Psi (plus A B) R p = t^(1/p) * Psi A P p + u^(1/p) * Psi B Q p := by
  let R : Law (A.X ⊕ B.X) :=
    ⟨Sum.elim (fun i => t*P.p i) (fun j => u*Q.p j),by
      rintro (i|j)
      · exact mul_nonneg ht (P.nonneg _)
      · exact mul_nonneg hu (Q.nonneg _),by
      simp [Fintype.sum_sum_type,← mul_sum,P.total,Q.total,he]⟩
  refine ⟨R,?_⟩
  rw [sum_expr _ _ _ hp]
  exact congrArg₂ (·+·) (psi_scale A P (fun i => R.p (inl i)) ht (fun _ => rfl))
    (psi_scale B Q (fun i => R.p (inr i)) hu (fun _ => rfl))

theorem Dp_direct_away (hp : 0 < p) (hne : p ≠ 1) :
    Dp (plus A B) p = Dp A p + Dp B p := by
  have ha := Dp_pos A p
  have hb := Dp_pos B p
  have hd := add_pos ha hb
  apply Dp_of_extreme _ hp hne hd.le
  · intro R
    let f (i : A.X) := R.p (inl i)
    let g (j : B.X) := R.p (inr j)
    have hf (i : A.X) : 0 ≤ f i := R.nonneg _
    have hg (j : B.X) : 0 ≤ g j := R.nonneg _
    obtain ⟨P,hP⟩ := normalize_law f hf
    obtain ⟨Q,hQ⟩ := normalize_law g hg
    have ht := sum_nonneg (s:=univ) fun i _ => hf i
    have hu := sum_nonneg (s:=univ) fun j _ => hg j
    have he : ∑ i, f i + ∑ j, g j = 1 := by
      simpa only [plus,Fintype.sum_sum_type] using R.total
    rw [sum_expr _ _ _ hp]
    have h1 := (psi_extreme A P hp hne).mul (rpow_nonneg ht (1/p))
    have h2 := (psi_extreme B Q hp hne).mul (rpow_nonneg hu (1/p))
    rw [← psi_scale A P f ht hP] at h1
    rw [← psi_scale B Q g hu hQ] at h2
    exact (h1.add h2).trans (mix_two hp ha hb ht hu he)
  · obtain ⟨P,hP⟩ := at_Dp A hp hne
    obtain ⟨Q,hQ⟩ := at_Dp B hp hne
    obtain ⟨R,hR⟩ := sum_realize A B P Q (div_nonneg ha.le hd.le) (div_nonneg hb.le hd.le)
      (by rw [← add_div,div_self hd.ne']) hp
    refine ⟨R,?_⟩
    rw [hR,hP,hQ,mix_at ha hd,mix_at hb hd,← add_div,rpow_sub hd,rpow_one]

theorem Dp_direct (hp : 0 < p) : Dp (plus A B) p = Dp A p + Dp B p := by
  rcases eq_or_ne p 1 with h|h
  · subst p
    exact at_one_of_away (Dp (plus A B)) (fun q => Dp A q + Dp B q)
      (continuousAt_Dp _) ((continuousAt_Dp _).add (continuousAt_Dp _))
      (fun q h => Dp_direct_away A B (zero_lt_one.trans h) h.ne')
  exact Dp_direct_away A B hp h

variable (m : ℕ+)

theorem psi_ref (hp : 0 < p) (P : Law (Fin m)) :
    Psi (J m) P p = ∑ i, (P.p i)^(1/p) := by
  simp [Psi,J,idChan,Law.pure,ite_pow,apply_ite (fun a : ℝ => a^p),zero_rpow hp.ne']

theorem Dp_ref_away (hp : 0 < p) (hne : p ≠ 1) : Dp (J m) p = m.val := by
  have hm := (Nat.cast_pos (α:=ℝ)).mpr m.pos
  apply Dp_of_extreme _ hp hne hm.le
  · intro P
    have he := mix_opt hp (fun _ : Fin m => (1:ℝ)) P.p (fun _ => one_pos)
      P.nonneg P.total (by simpa using hm)
    rw [psi_ref _ hp]
    simpa using he
  · refine ⟨uniform m,?_⟩
    rw [psi_ref _ hp,rpow_sub hm,rpow_one]
    simp [uniform,Real.inv_rpow hm.le,div_eq_mul_inv]

theorem Dp_ref (hp : 0 < p) : Dp (J m) p = m.val := by
  rcases eq_or_ne p 1 with h|h
  · subst p
    exact at_one_of_away (Dp (J m)) (fun _ => (m.val:ℝ))
      (continuousAt_Dp _) continuousAt_const
      (fun q h => Dp_ref_away m (zero_lt_one.trans h) h.ne')
  exact Dp_ref_away m hp h
end Info.Scale
