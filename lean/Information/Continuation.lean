import Information.Mark
import Information.Profiles
noncomputable section
open Finset
open scoped Classical
namespace Info
variable {I Y S Z U : Type} [Fintype I] [Fintype Y] [Fintype S] [Fintype Z] [Fintype U]

def matrixSet (A : Channel I Y) (S Z : Type) [Fintype Z] :=
  {f : S × Z → ℝ | ∃ C : Channel S Z, Sim A C ∧ ∀ s z, f (s,z) = (C s).p z}
theorem matrix_properties [Nonempty I] (A : Channel I Y) (S Z : Type)
    [Fintype S] [Fintype Z] [Nonempty Z] :
    IsCompact (matrixSet A S Z) ∧ Convex ℝ (matrixSet A S Z) := by
  let M (r : Rule I Y S Z) (j : S × Z) := (play A r j.1).p j.2
  let g := fun p : Rule I Y S Z → ℝ => fun j => ∑ i, p i * M i j
  have cg : Continuous g := continuous_pi fun j =>
    continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
  have h : matrixSet A S Z = {x : S × Z → ℝ | ∃ p : Law (Rule I Y S Z), ∀ j, x j = g p.p j} := by
    ext x
    constructor
    · rintro ⟨C,hC,he⟩
      obtain ⟨p,hp⟩ := (sim_mix _ _).mp hC
      exact ⟨p,fun j => (he _ _).trans (hp _ _)⟩
    rintro ⟨p,hp⟩
    exact ⟨combine p (play A),(sim_mix _ _).mpr ⟨p,by intros;rfl⟩,fun s z => hp (s,z)⟩
  rw [h]
  refine ⟨?_,mixed_convex M⟩
  convert (isCompact_stdSimplex (Rule I Y S Z)).image cg using 1
  ext x
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p.p,⟨p.nonneg,p.total⟩,(funext hp).symm⟩
  rintro ⟨p,⟨hp,hu⟩,rfl⟩
  exact ⟨⟨p,hp,hu⟩,by intros;rfl⟩

theorem continuation (p q : Law Z) :
    IsGreatest (Set.range (fun f : Z → Set.Icc (0:ℝ) 1 =>
      |(∑ z, (f z).val*p.p z) - ∑ z, (f z).val*q.p z|)) (TV p q) := by
  have upper (r s : Law Z) (f : Z → Set.Icc (0:ℝ) 1) :
      (∑ z, (f z).val*r.p z) - ∑ z, (f z).val*s.p z ≤ TV r s := by
    rw [tv_common]
    simpa using reward_row r s 1 (fun z => (f z).val) (fun z => (f z).property.1)
      1 zero_le_one (fun z => (f z).property.2) (1-common 1 r s)
      (fun E => (short_max _ _ _).2 (Set.mem_range_self E))
  constructor
  · obtain ⟨E,he⟩ := (short_max 1 p q).1
    refine ⟨fun z => if z ∈ E then ⟨1,zero_le_one,le_rfl⟩ else ⟨0,le_rfl,zero_le_one⟩,?_⟩
    have hn := (short_max 1 p q).2 (Set.mem_range_self ∅)
    simp [short,Law.mass] at hn
    simp only [short,one_mul,Law.mass] at he
    simp only [apply_ite Subtype.val,ite_mul,one_mul,zero_mul,← sum_filter,
      filter_mem_eq_inter,univ_inter,he,abs_of_nonneg (sub_nonneg.mpr hn),tv_common]
  rintro _ ⟨f,rfl⟩
  have hl := upper q p f
  rw [show TV q p = TV p q by simp [tv_common,common,min_comm]] at hl
  exact abs_le.mpr ⟨by linarith,upper p q f⟩

omit [Fintype I] [Fintype S] in
theorem input_dependent [Nonempty I] (A : Channel I Y) (B : Channel S Z) :
    ∀ s : S, ∃ C : Channel S Z, Sim A C ∧ (∀ z, (B s).p z = (C s).p z) ∧ TV (B s) (C s) = 0 := by
  intro s
  refine ⟨fun _ => B s,⟨Z,inferInstance,B s,fun _ _ => Classical.arbitrary I,
    fun z _ => z,?_⟩,fun _ => rfl,?_⟩
  · intro _ y
    have h (z : Z) : ((A (Classical.arbitrary I)).map (fun _ => z)).p y =
        if z = y then 1 else 0 := by
      rw [Law.map]
      by_cases he : z = y <;> simp [he,Law.total]
    simp [h,mul_ite]
  rw [tv_common]
  simp [common,Law.total]

theorem dominate_iff [Nonempty S] [Nonempty Z] (B : Channel S Z)
    (C : Channel S Z) (t ε : ℝ) (he : 0 ≤ ε) :
    worst t B C ≤ ε ↔ ∃ D : Channel S Z, ∀ s z, (B s).p z ≤ t*(C s).p z + ε*(D s).p z := by
  constructor
  · intro h
    let m (s : S) (z : Z) := max ((B s).p z - t*(C s).p z) 0
    have hp s z : 0 ≤ m s z := le_max_right _ _
    have hu (s : S) : ∑ z, m s z ≤ ε := by
      rw [show ∑ z, m s z = 1-common t (B s) (C s) from (common_eq _ _ _).symm]
      obtain ⟨E,hE⟩ := (short_max t (B s) (C s)).1
      exact hE.ge.trans ((le_peak (test t B C) (s,E)).trans h)
    let q := uniform Z
    rcases he.eq_or_lt with he|he
    · refine ⟨fun _ => q,fun s z => ?_⟩
      have hh := (single_le_sum (f:=m s) (fun z _ => hp s z) (mem_univ z)).trans (hu s)
      rw [← he,zero_mul,add_zero]
      exact sub_nonpos.mp ((le_max_left _ _).trans (hh.trans he.ge))
    let D (s : S) : Law Z :=
      ⟨fun z => (m s z + (ε-∑ y, m s y)*q.p z)/ε,
       fun z => div_nonneg (add_nonneg (hp _ _) (mul_nonneg (sub_nonneg.mpr (hu s)) (q.nonneg _))) he.le,
       by rw [← sum_div,sum_add_distrib,← mul_sum,q.total,mul_one,add_sub_cancel,div_self he.ne']⟩
    refine ⟨D,fun s z => ?_⟩
    dsimp only [D]
    rw [mul_div_cancel₀ _ he.ne']
    exact sub_le_iff_le_add'.mp (le_trans (le_max_left _ _)
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hu s)) (q.nonneg z))))
  rintro ⟨D,hD⟩
  apply peak_le
  rintro ⟨s,E⟩
  simp only [test,short,Law.mass]
  have hh := sum_le_sum (s:=E) (fun z _ => hD s z)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
  exact sub_le_iff_le_add'.mpr (hh.trans (add_le_add le_rfl (mul_le_of_le_one_right he
    ((D s).mass_le E))))

theorem numerical_loss : (1:ℝ)-0.99 = 0.01-0 ∧ (0.01:ℝ) > 0 := by norm_num
end Info
