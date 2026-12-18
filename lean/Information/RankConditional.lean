import Information.RankPrivate
import Information.RankSlope
import Mathlib.Analysis.MeanInequalities

/-! Conditional overlaps. Zero denominators retain the stipulated value one,
    and a zero numerator gives infinite negative log when the denominator is live. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable (t : Info.Law X)

def part (K : Channel X Y) (y : Y) := ∏ i, ((K i).p y)^t.p i

lemma part_nn (K : Channel X Y) (y : Y) : 0 ≤ part t K y :=
  prod_nonneg fun i _ => rpow_nonneg ((K i).nonneg _) _

lemma part_pos (K : Channel X Y) (y : Y) :
    0 < part t K y ↔ ∀ i, 0 < t.p i → i ∈ branch K y := by
  constructor
  · intro h i hi
    by_contra hn
    have he : (K i).p y = 0 := le_antisymm (le_of_not_gt hn) ((K i).nonneg _)
    apply h.ne'
    apply prod_eq_zero (mem_univ i)
    rw [he,zero_rpow hi.ne']
  · intro h
    apply prod_pos
    intro i _
    rcases (t.nonneg i).eq_or_lt with hi|hi
    · simp [← hi]
    exact rpow_pos_of_pos (h i hi) _

lemma hell_support (K : Channel X Y) :
    0 < hell K t.p ↔ ∃ y, ∀ i, 0 < t.p i → i ∈ branch K y := by
  constructor
  · intro h
    by_contra hn
    apply h.not_le
    exact sum_nonpos fun y _ => le_of_not_gt (fun e => hn ⟨y,(part_pos _ _ _).mp e⟩)
  · rintro ⟨y,hy⟩
    exact sum_pos' (fun z _ => part_nn t K z) ⟨y,mem_univ _,(part_pos _ _ _).mpr hy⟩

lemma hell_bounds (K : Channel X Y) : 0 ≤ hell K t.p ∧ hell K t.p ≤ 1 := by
  refine ⟨sum_nonneg fun y _ => part_nn t K y,?_⟩
  apply le_trans (sum_le_sum (s:=univ) (fun y _ => geom_mean_le_arith_mean_weighted univ t.p
    (fun i => (K i).p y) (fun i _ => t.nonneg i) t.total (fun i _ => (K i).nonneg _)))
  rw [sum_comm]
  simp [← mul_sum,Info.Law.total]

lemma part_refine (A : Exp X) [Nonempty Z] (W : A.Y → Channel X Z) (y : A.Y) :
    (∑ z, part t (refineExp A W).W (y,z)) = part t A.W y * hell (W y) t.p := by
  rw [hell,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [part,part,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => mul_rpow ((A.W i).nonneg _) ((W y i).nonneg _)

lemma hell_refine (A : Exp X) [Nonempty Z] (W : A.Y → Channel X Z) :
    hell (refineExp A W).W t.p = ∑ y, part t A.W y * hell (W y) t.p := by
  change (∑ u : A.Y × Z, part t (refineExp A W).W u) = _
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun y _ => part_refine t A W y

lemma hell_dom [Nonempty X] {A D : Exp X} (h : dom D A) : hell D.W t.p ≤ hell A.W t.p := by
  obtain ⟨W,he⟩ := refine_of_dom A D h
  rw [← (hell_complete _ _).mp he _ t.nonneg t.total,hell_refine]
  exact sum_le_sum fun y _ => mul_le_of_le_one_right (part_nn _ _ _) (hell_bounds _ _).2

def retention (a b : ℝ) := if a = 0 then 1 else b / a
def condOverlap (A D : Exp X) := retention (hell A.W t.p) (hell D.W t.p)

lemma cond_formula (A : Exp X) [Nonempty Z] (W : A.Y → Channel X Z) (hh : 0 < hell A.W t.p) :
    condOverlap t A (refineExp A W) =
    ∑ y ∈ univ.filter (fun y => 0 < part t A.W y),
      (part t A.W y / hell A.W t.p) * hell (W y) t.p := by
  rw [condOverlap,retention,if_neg hh.ne',hell_refine,sum_div,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  split
  · exact (div_mul_eq_mul_div _ _ _).symm
  · rename_i h
    simp [le_antisymm (le_of_not_gt h) (part_nn t A.W y)]

lemma cond_product (A B : Exp X) (hh : 0 < hell A.W t.p) :
    condOverlap t A (joinE A B) = hell B.W t.p := by
  rw [condOverlap,retention,if_neg hh.ne']
  change hell (sameProduct A.W B.W) t.p / _ = _
  rw [hell_product,mul_div_cancel_left₀ _ hh.ne']

lemma ratio_chain {a b c : ℝ} (ha : b ≤ a) (hb : c ≤ b) (hc : 0 ≤ c) :
    retention a c = retention a b * retention b c := by
  by_cases h : a = 0
  · have hh : b = 0 := by linarith
    simp [retention,h,hh]
  by_cases h' : b = 0
  · have hh : c = 0 := by linarith
    simp [retention,h,h',hh]
  simp [retention,h,h']

def negBits (x : ℝ) : WithTop ℝ := if x = 0 then ⊤ else ↑(-logb 2 x)

lemma negBits_mul (x y : ℝ) : negBits (x*y) = negBits x + negBits y := by
  by_cases hx : x = 0
  · simp [negBits,hx]
  by_cases hy : y = 0
  · simp [negBits,hy]
  simp [negBits,hx,hy,logb_mul hx hy,neg_add,WithTop.coe_add,add_comm]

lemma overlap_chain [Nonempty X] {A B C : Exp X} (h : dom B A) (k : dom C B) :
    condOverlap t A C = condOverlap t A B * condOverlap t B C ∧
    negBits (condOverlap t A C) = negBits (condOverlap t A B) + negBits (condOverlap t B C) := by
  have e : condOverlap t A C = condOverlap t A B * condOverlap t B C :=
    ratio_chain (hell_dom t h) (hell_dom t k) (hell_bounds _ _).1
  exact ⟨e,by rw [e,negBits_mul]⟩

lemma overlap_insufficient [Nontrivial X] {A : Exp X} (he : cancelsEq A)
    (hn : ¬cancelsOrder A) :
    ∃ B C, (∀ t : Info.Law X, hell B.W t.p ≤ hell C.W t.p) ∧ ¬dom B C ∧ ¬dom C B := by
  obtain ⟨B,C,h,hbc,_⟩ := strict_comparison he hn
  refine ⟨B,C,fun t => ?_,h⟩
  have hh := hell_dom t hbc
  change hell (sameProduct A.W B.W) t.p ≤ hell (sameProduct A.W C.W) t.p at hh
  rw [hell_product,hell_product] at hh
  exact le_of_mul_le_mul_left hh (hell_pos A.W ((cancels_iff A).mp he) _)

end Info.Rank
