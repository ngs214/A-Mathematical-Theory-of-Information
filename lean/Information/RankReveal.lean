import Information.RankMerged

/-! A refinement that reveals the state on one output decreases precisely
    the overlaps of distinct pairs on that output. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X Y Z : Type} [Fintype Y] [Fintype Z]

def rho (p q : Info.Law Y) := ∑ y, √(p.p y) * √(q.p y)

lemma rho_one (p q : Info.Law Y) : rho p q = 1 ↔ p = q := by
  constructor
  · intro h
    have hz : ∑ y, (√(p.p y) - √(q.p y))^2 = 0 := by
      simp only [sub_sq,sq_sqrt (p.nonneg _),sq_sqrt (q.nonneg _),mul_assoc,
        sum_add_distrib,sum_sub_distrib,← mul_sum,p.total,q.total]
      unfold rho at h
      linarith
    have he : p.p = q.p := by
      funext y
      have := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz y (mem_univ _)
      exact (Real.sqrt_inj (p.nonneg y) (q.nonneg y)).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp this))
    cases p
    cases q
    congr
  · rintro rfl
    simp [rho,Real.mul_self_sqrt (p.nonneg _),p.total]

lemma rho_prod (p q : Info.Law Y) (u v : Info.Law Z) :
    rho (p.prod u) (q.prod v) = rho p q * rho u v := by
  rw [rho,rho,rho,Fintype.sum_prod_type,sum_mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  simp only [Info.Law.prod,sqrt_mul (p.nonneg y),sqrt_mul (q.nonneg y)]
  ring

lemma rho_pos (p q : Info.Law Y) (y : Y) (hp : 0 < p.p y) (hq : 0 < q.p y) :
    0 < rho p q :=
  sum_pos' (fun _ _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    ⟨y,mem_univ _,mul_pos (sqrt_pos.mpr hp) (sqrt_pos.mpr hq)⟩

lemma rho_pure (y z : Y) : rho (Info.Law.pure y) (Info.Law.pure z) =
    if y = z then 1 else 0 := by
  simp [rho,Info.Law.pure,apply_ite Real.sqrt,ite_mul,mul_ite,eq_comm]

variable [Fintype X] [Nonempty X]

omit [Nonempty X] in
lemma rho_iso {A B : Exp X} (h : iso A B) (i j : X) :
    rho (A.W i) (A.W j) = rho (B.W i) (B.W j) := by
  obtain ⟨D,E,he⟩ := coupling h
  calc
    _ = ∑ y, ∑ z, √((A.W i).p y * (D y).p z) * √((A.W j).p y * (D y).p z) := by
      refine sum_congr rfl fun y _ => ?_
      simp only [sqrt_mul ((A.W i).nonneg _),sqrt_mul ((A.W j).nonneg _),mul_mul_mul_comm
        (√((A.W i).p y)) _ (√((A.W j).p y)),mul_self_sqrt ((D y).nonneg _),
        ← mul_sum,Info.Law.total,mul_one]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      simp only [he _ (Set.mem_univ _),sqrt_mul ((B.W i).nonneg _),sqrt_mul ((B.W j).nonneg _),
        mul_mul_mul_comm (√((B.W i).p z)) _ (√((B.W j).p z)),mul_self_sqrt ((E z).nonneg _),
        ← mul_sum,Info.Law.total,mul_one]

def reveal (A : Exp X) (y : A.Y) : Exp X :=
  refineExp A (fun z i => Info.Law.pure (if z = y then some i else none))

lemma reveal_rho (A : Exp X) (y : A.Y) (i j : X) (hne : i ≠ j) :
    rho ((reveal A y).W i) ((reveal A y).W j) =
    rho (A.W i) (A.W j) - √((A.W i).p y) * √((A.W j).p y) := by
  simp only [rho,reveal,refineExp,linked,Fintype.sum_prod_type,
    sqrt_mul ((A.W i).nonneg _),sqrt_mul ((A.W j).nonneg _)]
  have hh := sum_ite_eq' univ y (fun z => √((A.W i).p z) * √((A.W j).p z))
  rw [if_pos (mem_univ y)] at hh
  rw [← hh]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  simp only [mul_mul_mul_comm (√((A.W i).p z)) _ (√((A.W j).p z)),← mul_sum]
  simp only [Info.Law.pure,apply_ite Real.sqrt,ite_mul,mul_ite,sqrt_one,sqrt_zero]
  by_cases h : z = y <;> simp [h,hne]

def revealsVia (A B : Exp X) (y : A.Y) := iso (joinE A B) (reveal A y)

lemma reveal_factor (A : Exp X) (ha : allFactors A) (y : A.Y) :
    ∃ B, revealsVia A B y :=
  ha (reveal A y) (refine_dom _ _)

lemma reveal_pair {A B : Exp X} {y : A.Y} (h : revealsVia A B y)
    (i j : X) (hne : i ≠ j) (z : A.Y) (hi : i ∈ branch A.W z) (hj : j ∈ branch A.W z) :
    B.W i ≠ B.W j ↔ i ∈ branch A.W y ∧ j ∈ branch A.W y := by
  have he := rho_iso h i j
  change rho ((A.W i).prod (B.W i)) ((A.W j).prod (B.W j)) = _ at he
  rw [rho_prod,reveal_rho A y i j hne] at he
  have hp := rho_pos (A.W i) (A.W j) z hi hj
  rw [ne_eq,← rho_one]
  constructor
  · intro hn
    have hh : √((A.W i).p y) * √((A.W j).p y) ≠ 0 := by
      intro hz
      rw [hz,sub_zero] at he
      exact hn (mul_left_cancel₀ hp.ne' (he.trans (mul_one _).symm))
    have ht := lt_of_le_of_ne (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) hh.symm
    exact ⟨sqrt_pos.mp (pos_of_mul_pos_left ht (sqrt_nonneg _)),
      sqrt_pos.mp (pos_of_mul_pos_right ht (sqrt_nonneg _))⟩
  · rintro ⟨ha,hb⟩ h'
    rw [h',mul_one] at he
    have := mul_pos (sqrt_pos.mpr (show 0 < (A.W i).p y from ha))
      (sqrt_pos.mpr (show 0 < (A.W j).p y from hb))
    linarith

end Info.Rank
