import Information.ScaleResidual

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Info.Scale.Shortfall

variable {I Y S U Z : Type} [Fintype I] [Fintype Y] [Fintype S] [Fintype U] [Fintype Z]
  {A : Channel I Y} {t ε : ℝ}

def entries (C : Channel S U) (j : S × U) := (C j.1).p j.2

def region (A : Channel I Y) (S U : Type) [Fintype S] [Fintype U] (t ε : ℝ) :=
  (fun p : (S × U → ℝ) × (S × U → ℝ) => t • p.1 + ε • p.2) ''
    ((matrixSet A S U) ×ˢ (matrixSet (idChan S) S U))

theorem direct_sim (D : Channel S U) : Sim (idChan S) D := by
  refine ⟨S → U,inferInstance,table D,fun _ => id,id,fun s u => ?_⟩
  rw [table_realizes D s u]
  simp only [Law.map,idChan,id_eq,Law.pure]
  apply sum_congr rfl
  intro g _
  rw [sum_eq_single s]
  · simp [mul_ite]
  · intro x _ hx
    simp [hx.symm]
  · simp

omit [Fintype I] in
theorem region_iff (q : S × U → ℝ) :
    q ∈ region A S U t ε ↔ ∃ C D : Channel S U, Sim A C ∧ q = t • entries C + ε • entries D := by
  constructor
  · rintro ⟨⟨x,y⟩,⟨⟨C,hc,hx⟩,⟨D,_,hy⟩⟩,rfl⟩
    refine ⟨C,D,hc,?_⟩
    have h : x = entries C := funext fun j => hx j.1 j.2
    have k : y = entries D := funext fun j => hy j.1 j.2
    rw [h,k]
  rintro ⟨C,D,hc,rfl⟩
  exact ⟨(entries C,entries D),⟨⟨C,hc,fun _ _ => rfl⟩,⟨D,direct_sim D,fun _ _ => rfl⟩⟩,rfl⟩

variable [Nonempty I] [Nonempty S] [Nonempty U]

theorem geometry (A : Channel I Y) (S U : Type) [Fintype S] [Fintype U] [Nonempty S]
    [Nonempty U] (t ε : ℝ) :
    (region A S U t ε).Nonempty ∧ IsCompact (region A S U t ε) ∧ Convex ℝ (region A S U t ε) := by
  obtain ⟨ck,vk⟩ := matrix_properties A S U
  obtain ⟨cd,vd⟩ := matrix_properties (idChan S) S U
  let f : (S × U → ℝ) × (S × U → ℝ) → (S × U → ℝ) := fun p => t • p.1 + ε • p.2
  have h : Continuous f := (continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)
  refine ⟨?_,(ck.prod cd).image h,?_⟩
  · obtain ⟨C,hc,_⟩ := H_attain A (fun _ : S => fun _ : U => (0:ℝ))
    exact ⟨_,(region_iff _).mpr ⟨C,C,hc,rfl⟩⟩
  rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩ _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ a b ha hb he
  refine ⟨(a • x + b • u,a • y + b • v),⟨vk hx hu ha hb he,vd hy hv ha hb he⟩,?_⟩
  funext j
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem region_min (A : Channel I Y) (W : Channel S U) (t ε : ℝ) :
    ∃ q ∈ region A S U t ε, IsMinOn (cost (entries W)) (region A S U t ε) q :=
  cost_min (geometry A S U t ε).1 (geometry A S U t ε).2.1 _

theorem loss_iff (A : Channel I Y) (W : Channel S U) (t : ℝ) (he : 0 ≤ ε) :
    loss t A W ≤ ε ↔ ∃ q ∈ region A S U t ε, entries W ≤ q := by
  constructor
  · intro h
    obtain ⟨C,hc,hk⟩ := (loss_game t A W).1
    obtain ⟨D,hd⟩ := (dominate_iff W C t ε he).mp (hk.le.trans h)
    exact ⟨_,(region_iff _).mpr ⟨C,D,hc,rfl⟩,fun j => hd j.1 j.2⟩
  rintro ⟨q,hq,hw⟩
  obtain ⟨C,D,hc,rfl⟩ := (region_iff _).mp hq
  exact ((loss_game t A W).2.1 C hc).trans
    ((dominate_iff W C t ε he).mpr ⟨D,fun s u => hw (s,u)⟩)

omit [Nonempty S] [Nonempty U] in
theorem pair_entries (p : S × U → ℝ) (D : Channel S U) :
    pairing p (entries D) = dot (fun s u => p (s,u)) D := by
  rw [pairing,Fintype.sum_prod_type]
  rfl

omit [Nonempty S] [Nonempty U] in
theorem pair_linear (p : S × U → ℝ) (C D : Channel S U) (t ε : ℝ) :
    pairing p (t • entries C + ε • entries D) =
      t * dot (fun s u => p (s,u)) C + ε * dot (fun s u => p (s,u)) D := by
  simp only [← pair_entries,pairing,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    mul_left_comm (p _) t,mul_left_comm (p _) ε,sum_add_distrib,mul_sum]

theorem support_max (A : Channel I Y) (p : S × U → ℝ) (ht : 0 ≤ t) (he : 0 ≤ ε) :
    IsGreatest (pairing p '' region A S U t ε)
      (t * H A (fun s u => p (s,u)) + ε * N (fun s u => p (s,u))) := by
  rw [← direct]
  constructor
  · obtain ⟨C,hc,h⟩ := H_attain A (fun s u => p (s,u))
    obtain ⟨D,_,k⟩ := H_attain (idChan S) (fun s u => p (s,u))
    refine ⟨_,(region_iff _).mpr ⟨C,D,hc,rfl⟩,?_⟩
    rw [pair_linear,h,k]
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨C,D,hc,rfl⟩ := (region_iff _).mp hq
  rw [pair_linear]
  exact add_le_add (mul_le_mul_of_nonneg_left (through _ hc) ht)
    (mul_le_mul_of_nonneg_left (through _ (direct_sim D)) he)

omit [Nonempty S] [Nonempty U] in
theorem group_sim (B : Channel S Z) (d : Z → U) : Sim B (groupOut B d) :=
  sim_pure id d (fun _ _ => rfl)

variable [Nonempty Z]

theorem group_loss (A : Channel I Y) (B : Channel S Z) (d : Z → U) (t : ℝ) :
    loss t A (groupOut B d) ≤ loss t A B := by
  have nn := loss_nonneg t A B
  obtain ⟨q,hq,hw⟩ := (loss_iff A B t nn).mp le_rfl
  obtain ⟨C,D,hc,rfl⟩ := (region_iff _).mp hq
  apply (loss_iff _ _ t nn).mpr
  refine ⟨_,(region_iff _).mpr ⟨groupOut C d,groupOut D d,sim_trans hc (group_sim C d),rfl⟩,?_⟩
  rintro ⟨s,u⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,entries,groupOut,Law.map,
    mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  split
  · exact hw (s,z)
  simp

theorem group_injective (A : Channel I Y) (B : Channel S Z) (d : Z → U)
    (hd : Function.Injective d) (t : ℝ) : loss t A (groupOut B d) = loss t A B := by
  apply le_antisymm (group_loss _ _ _ _)
  have e : groupOut (groupOut B d) (Function.invFun d) = B := by
    funext s
    have hh : Function.invFun d ∘ d = id := funext (Function.leftInverse_invFun hd)
    have ext (p q : Law Z) : p.p = q.p → p = q := by
      cases p; cases q; intro h; cases h; rfl
    apply ext
    funext z
    rw [groupOut,groupOut,Law.map_map,hh]
    simp [Law.map]
  exact le_trans (le_of_eq (congrArg (loss t A) e.symm)) (group_loss A (groupOut B d) _ t)

end Info.Scale.Shortfall
