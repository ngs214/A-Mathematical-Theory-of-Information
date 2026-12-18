import Information.ScaleSeparation

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Info.Scale.Shortfall

variable {I Y S U Z : Type} [Fintype I] [Fintype Y] [Fintype S] [Fintype U] [Fintype Z]
  [Nonempty I] [Nonempty S] [Nonempty U] {A : Channel I Y} {t ε : ℝ}

omit [Nonempty S] in
theorem H_cont (A : Channel I Y) : Continuous (fun F : S → U → ℝ => H A F) := by
  unfold H
  apply peak_cont.comp
  apply continuous_pi
  intro r
  apply continuous_finset_sum
  intro s _
  apply continuous_finset_sum
  intro u _
  exact ((continuous_apply u).comp (continuous_apply s)).mul continuous_const

omit [Nonempty S] in
theorem joint_floor (P : Law (S × U)) : 1 / (Fintype.card U:ℝ) ≤ N (joint P) := by
  have hp : (0:ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hp,mul_comm,← P.total,Fintype.sum_prod_type,N,mul_sum]
  apply sum_le_sum
  intro s _
  simpa using sum_le_sum (s:=univ) fun u _ => le_peak (joint P s) u

omit [Nonempty S] in
theorem N_cont : Continuous (fun F : S → U → ℝ => N F) :=
  continuous_finset_sum _ fun s _ => peak_cont.comp (continuous_apply s)

def rawGap (A : Channel I Y) (B : Channel S Z) (t : ℝ) (p : S × U → ℝ) :=
  let F := fun s u => p (s,u)
  max (H B F - t * H A F) 0 / N F

theorem raw_continuous (A : Channel I Y) (B : Channel S Z) (t : ℝ) :
    ContinuousOn (rawGap (U:=U) A B t) (stdSimplex ℝ (S × U)) := by
  let f := fun p : S × U → ℝ => fun s u => p (s,u)
  have hc : Continuous f := continuous_pi fun s => continuous_pi fun u => continuous_apply (s,u)
  exact ((((H_cont B).comp hc).sub (continuous_const.mul ((H_cont A).comp hc))).max
    continuous_const).continuousOn.div (N_cont.comp hc).continuousOn
    (fun x hx => (prior_pos (⟨x,hx.1,hx.2⟩ : Law (S × U))).ne')

theorem compact_max (A : Channel I Y) (B : Channel S Z) (U : Type) [Fintype U] [Nonempty U]
    (t : ℝ) : ∃ P : Law (S × U), ∀ Q : Law (S × U), guessGap t A B Q ≤ guessGap t A B P := by
  let p := Law.pure (Classical.arbitrary (S × U))
  obtain ⟨x,hx,hm⟩ := (isCompact_stdSimplex (S × U)).exists_isMaxOn
    ⟨p.p,p.nonneg,p.total⟩ (raw_continuous A B t)
  exact ⟨⟨x,hx.1,hx.2⟩,fun Q => hm (show Q.p ∈ stdSimplex ℝ (S × U) from ⟨Q.nonneg,Q.total⟩)⟩

def taskSpace (S U : Type) [Fintype S] := stdSimplex ℝ S ×ˢ Set.Icc (0 : S → U → ℝ) 1

theorem task_compact (S U : Type) [Fintype S] [Fintype U] :
    IsCompact (taskSpace S U) := (isCompact_stdSimplex S).prod isCompact_Icc

def matrixAt (x : (S → ℝ) × (S → U → ℝ)) (s : S) (u : U) := x.1 s * x.2 s u
omit [Nonempty I] [Nonempty S] [Nonempty U] [Fintype S] [Fintype U] in
theorem matrix_cont : Continuous (matrixAt (S:=S) (U:=U)) := by
  exact continuous_pi fun s => continuous_pi fun u =>
    ((continuous_apply s).comp continuous_fst).mul ((continuous_apply u).comp
      ((continuous_apply s).comp continuous_snd))

theorem compact_decision (A : Channel I Y) (B : Channel S Z) (U : Type) [Fintype U] [Nonempty U]
    (t : ℝ) : ∃ D : Task S U, ∀ E : Task S U,
      H B E.matrix - t * H A E.matrix ≤ H B D.matrix - t * H A D.matrix := by
  let p := Law.pure (Classical.arbitrary S)
  have hne : (taskSpace S U).Nonempty := ⟨(p.p,0),⟨p.nonneg,p.total⟩,le_rfl,zero_le_one⟩
  let g := fun x : (S → ℝ) × (S → U → ℝ) => H B (matrixAt x) - t * H A (matrixAt x)
  have hc : Continuous g :=
    ((H_cont B).comp matrix_cont).sub (continuous_const.mul ((H_cont A).comp matrix_cont))
  obtain ⟨x,hx,hm⟩ := (task_compact S U).exists_isMaxOn hne hc.continuousOn
  let D : Task S U := ⟨⟨x.1,hx.1.1,hx.1.2⟩,x.2,fun s u => ⟨hx.2.1 s u,hx.2.2 s u⟩⟩
  refine ⟨D,fun E => ?_⟩
  have hy : (E.prior.p,E.reward) ∈ taskSpace S U :=
    ⟨⟨E.prior.nonneg,E.prior.total⟩,fun s u => (E.bound s u).1,fun s u => (E.bound s u).2⟩
  change g (E.prior.p,E.reward) ≤ g x
  exact hm hy

/-- Take the last maximum over laws on the target input and fixed answer set
    first. Then apply the positive-part minimization separately to each d. -/
theorem residual_route (A : Channel I Y) (B : Channel S Z) (U : Type) [Fintype U] [Nonempty U]
    (ht : 0 ≤ t) :
    ∃ P : Law (S × U), let e := guessGap t A B P
      IsGreatest (Set.range (fun Q : Law (S × U) => guessGap t A B Q)) e ∧
      restricted U t A B = e ∧
      ∀ d : Z → U, ∃ q ∈ region A S U t e,
        IsMinOn (cost (entries (groupOut B d))) (region A S U t e) q ∧
        residual (entries (groupOut B d)) q = 0 ∧ entries (groupOut B d) ≤ q := by
  obtain ⟨P,hm⟩ := compact_max A B U t
  have he : 0 ≤ guessGap t A B P := div_nonneg (le_max_right _ _) (prior_pos P).le
  refine ⟨P,⟨Set.mem_range_self _,?_⟩,le_antisymm ((guess_bound_iff A B U ht he).mpr hm)
    (guess_upper t ht A B P le_rfl),?_⟩
  · rintro _ ⟨Q,rfl⟩
    exact hm Q
  intro d
  obtain ⟨q,hq,hmin⟩ := region_min A (groupOut B d) t (guessGap t A B P)
  have hz := vanishing B d ht he hm hq hmin
  exact ⟨q,hq,hmin,hz,residual_zero.mp hz⟩

omit [Nonempty S] in
theorem constant_target (A : Channel I Y) (P : Law (S × U)) (u : U)
    (hp : ∀ s v, v ≠ u → P.p (s,v) = 0) : H A (joint P) = 1 := by
  have hd (C : Channel S U) : dot (joint P) C = ∑ s, P.p (s,u) * (C s).p u := by
    apply sum_congr rfl
    intro s _
    rw [sum_eq_single u]
    · rfl
    · intro v _ hv
      rw [joint,hp _ _ hv,zero_mul]
    · simp
  have h1 : ∑ s, P.p (s,u) = 1 := by
    rw [← P.total,Fintype.sum_prod_type]
    exact sum_congr rfl fun s _ => (sum_eq_single u (fun v _ hv => hp _ _ hv) (by simp)).symm
  obtain ⟨C,_,hc⟩ := H_attain A (joint P)
  apply le_antisymm
  · rw [hc,hd,← h1]
    exact sum_le_sum fun s _ => mul_le_of_le_one_right (P.nonneg _) ((single_le_sum
      (f:=(C s).p) (fun _ _ => (C s).nonneg _) (mem_univ u)).trans_eq (C s).total)
  let r : Rule I Y S U := (fun _ => Classical.arbitrary I,fun _ => u)
  refine le_trans ?_ (le_peak (fun a : Rule I Y S U => dot (joint P) (play A a)) r)
  rw [hd]
  simp [r,play,Law.map,Law.total,h1]

end Info.Scale.Shortfall
