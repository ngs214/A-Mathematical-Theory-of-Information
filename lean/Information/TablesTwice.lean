import Information.TablesTriOverlap
import Information.TablesJoin
import Information.TablesProfiles
noncomputable section
open Finset
open scoped Classical
namespace Info.Triangle
open Bayes Tables

/-- The pair named by z is the complement of {z}. -/
def other (z x : X) := -z-x

theorem third : ∀ z x : X, z ≠ x → other z x ≠ z ∧ other z x ≠ x ∧
    ∀ y : X, y ≠ z → y ≠ x → y = other z x := by decide

theorem asks_twice (x z : X) (hz : z ≠ x) :
    (A.W x).p z = 1/2 ∧ (A.W x).p (other z x) = 1/2 ∧
      S z ∩ S (other z x) = {x} := by
  obtain ⟨h,k,_⟩ := third z x hz
  refine ⟨by simp [A,hz],by simp [A,k],?_⟩
  obtain ⟨i,hi⟩ := pair_overlap _ _ h.symm
  have he : x ∈ S z ∩ S (other z x) := ⟨(mem_S _ _).mpr hz,(mem_S _ _).mpr k⟩
  rw [hi,Set.mem_singleton_iff] at he
  rw [hi,he]

def half : Exp X := ⟨Option X,fun x =>
  ⟨fun v => match v with
    | none => 1/2
    | some y => if x = y then 1/2 else 0,
    fun v => by cases v <;> simp; split <;> norm_num,
    by rw [Fintype.sum_option]; norm_num⟩⟩

def forget (z : X) : Channel X (Option X) := fun y =>
  Law.pure (if z = y then none else some (other z y))

def simulate (z : X) : Channel (Option X) X := fun v =>
  Law.pure (match v with
    | none => z
    | some x => other z x)

theorem side_equiv (z : X) : Equivalent (S z) A.W half.W := by
  constructor
  · refine ⟨forget z,fun x hx v => ?_⟩
    have hz := (mem_S _ _).mp hx
    have e : ∀ y : X, (A.W x).p y =
        (if y = z then (1:ℝ)/2 else 0) + (if y = other z x then 1/2 else 0) := by
      intro y
      obtain ⟨h,k,he⟩ := third z x hz
      by_cases hy : y = z
      · simp [hy,A,hz,Ne.symm h]
      by_cases hy' : y = x
      · simp [hy',A,Ne.symm hz,Ne.symm k]
      simp [he y hy hy',A,k,h]
    change (half.W x).p v = ∑ y : X, (A.W x).p y * (forget z y).p v
    simp only [e,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,sum_ite_eq',mem_univ,if_true]
    have hk : other z (other z x) = x := by unfold other; abel
    cases v with
    | none => simp [half,forget,Law.pure,Ne.symm (third z x hz).1]
    | some v =>
      simp [half,forget,Law.pure,Ne.symm (third z x hz).1,hk]
  · refine ⟨simulate z,fun x hx y => ?_⟩
    have hz := (mem_S _ _).mp hx
    change (A.W x).p y = ∑ u : Option X, (half.W x).p u * (simulate z u).p y
    rw [Fintype.sum_option]
    simp only [half,simulate,Law.pure,ite_mul,zero_mul,sum_ite_eq',sum_ite_eq,mem_univ,if_true]
    obtain ⟨h,k,he⟩ := third z x hz
    by_cases hy : y = z
    · simp [hy,A,hz,h]
    by_cases hy' : y = x
    · simp [hy',A,hz,k]
    simp [he y hy hy',A,k,Ne.symm h]

theorem retain_supply (P Q : Exp X) (h : ∀ z, Supplies (S z) P.W Q.W) :
    Supplies Set.univ (prod A P).W (prod A Q).W := by
  choose D hD using h
  refine ⟨retain D,?_⟩
  rintro x _ ⟨z,v⟩
  change (A.W x).p z * (Q.W x).p v =
    (post (prod A P).W (retain D) x).p (z,v)
  rw [mix_row _ (fun _ => P.W) (fun _ _ _ => rfl)]
  by_cases e : z = x
  · simp [A,e]
  exact congrArg ((A.W x).p z * ·) (hD z x ((mem_S _ _).mpr e) v)

theorem double_equiv :
    Equivalent Set.univ (prod A A).W (prod A half).W :=
  ⟨retain_supply _ _ (fun z => (side_equiv z).1),
   retain_supply _ _ (fun z => (side_equiv z).2)⟩

theorem double_gain :
    increment A (prod A A) = increment A (prod A half) :=
  (increment_iff _ _ _).mpr double_equiv

theorem incomparable :
    ¬ Supplies Set.univ A.W half.W ∧ ¬ Supplies Set.univ half.W A.W := by
  constructor
  · rintro ⟨D,hD⟩
    have he : ∀ z : X, (D z).p (some 0) = 0 := by
      intro z
      obtain ⟨i,hi,hj⟩ := (show ∀ z : X, ∃ i : X, z ≠ i ∧ i ≠ 0 by decide) z
      have k := single_le_sum (f := fun y => (A.W i).p y * (D y).p (some 0))
        (fun y _ => mul_nonneg ((A.W i).nonneg y) ((D y).nonneg _)) (mem_univ z)
      have u := k.trans_eq (hD _ (Set.mem_univ i) _).symm
      simp only [A,half,if_neg hi,if_neg hj] at u
      exact le_antisymm (by linarith) ((D z).nonneg _)
    have e := hD 0 (Set.mem_univ _) (some 0)
    simp [half,A,he] at e
  · rintro ⟨D,hD⟩
    have he : ∀ z : X, (D none).p z = 0 := by
      intro z
      have k := single_le_sum (f := fun y => (half.W z).p y * (D y).p z)
        (fun y _ => mul_nonneg ((half.W z).nonneg y) ((D y).nonneg _)) (mem_univ none)
      have u := k.trans_eq (hD _ (Set.mem_univ z) _).symm
      simp only [A,half,if_true] at u
      exact le_antisymm (by linarith) ((D none).nonneg _)
    have e := (D none).total
    change ∑ z : X, (D none).p z = 1 at e
    simp [he] at e

theorem no_join_tree : ¬ ∃ E, Join S E Set.univ := by
  rintro ⟨E,h⟩
  exact impossible (all_tests h all_overlaps)

theorem no_realization (B : Exp X) : increment A (prod A B) ≠ increment A J := by
  intro e
  obtain ⟨hg,hh⟩ := gains B
  rw [e,desired.1] at hg
  rw [e,desired.2] at hh
  linarith [triangle_TV (B.W 0) (B.W 1) (B.W 2)]

end Info.Triangle
