import Information.RankAllocation

/-! The extremum over strictly positive shares and substitution of positive
    blocks, including the limit at and below order −1. -/
noncomputable section
namespace Info.Rank.Allocation
open Finset Real Filter
open scoped Classical Topology
variable {I J : Type} [Fintype I] [Fintype J] {p r : ℝ} (w : Weights I)

def bound (r : ℝ) (q : Law I) := ∑ i, w.a i * q i ^ (-r)
def block (r : ℝ) (t : ℝ) (q : Law I) := ∑ i, w.a i * (t*q i) ^ (-r)

lemma block_scale (r : ℝ) {t : ℝ} (ht : 0 < t) (q : Law I) :
    block w r t q = t ^ (-r) * bound w r q := by
  rw [block,bound,mul_sum]
  exact sum_congr rfl fun i _ => by rw [mul_rpow ht.le (q.pos i).le,mul_left_comm]

def lift (q : Law I) : Info.Law I := ⟨q.mass,fun i => (q.pos i).le,q.total⟩

lemma price_eq (r : ℝ) (q : Law I) :
    price w (1/(1+r)) (lift q) = (bound w r q : EReal) := by
  have h : ¬ missing w (lift q) := by rintro ⟨i,_,e⟩; exact (q.pos i).ne' e
  rw [price,if_neg (by simp [h])]
  have he : 1-1/(1/(1+r)) = -r := by rw [one_div,one_div,inv_inv];ring
  simp only [weighted,he,lift,bound]

def equalityShare (hw : ∀ i, 0 < w.a i) (p : ℝ) : Law I where
  mass := (star w p).p
  total := (star w p).total
  pos i := div_pos (rpow_pos_of_pos (hw i) _) (S_pos w _)

theorem factor (hw : ∀ i, 0 < w.a i) (hr : -1 < r) (hne : r ≠ 0) :
    let p := 1/(1+r)
    bound w r (equalityShare w hw p) = normP w p ∧
    (0 < r → IsLeast (Set.range (bound w r)) (normP w p)) ∧
    (r < 0 → IsGreatest (Set.range (bound w r)) (normP w p)) ∧
    ∀ q, bound w r q = normP w p → ∀ i, q i = (star w p).p i := by
  let p := 1/(1+r)
  have h0 : 0 < 1+r := by linarith
  have hp : valid w p := ⟨(div_pos one_pos h0).ne',fun _ => hw⟩
  have hopt : bound w r (equalityShare w hw p) = normP w p := by
    apply EReal.coe_injective
    rw [← price_eq w r]
    exact optimum w hp
  have cmp (q : Law I) (h : lift q ≠ star w p) :
      (0 < r → normP w p < bound w r q) ∧ (r < 0 → bound w r q < normP w p) := by
    constructor
    · intro h'
      apply EReal.coe_lt_coe_iff.mp
      rw [← price_eq w r]
      exact minimum w hp ((div_lt_one h0).mpr (by linarith)) _ h
    · intro h'
      apply EReal.coe_lt_coe_iff.mp
      rw [← price_eq w r]
      exact maximum w ((lt_div_iff₀ h0).mpr (by linarith)) _ h
  have eq (q : Law I) (h : lift q = star w p) : bound w r q = normP w p := by
    apply EReal.coe_injective
    rw [← price_eq w r,h]
    exact optimum w hp
  refine ⟨hopt,fun h => ⟨⟨_,hopt⟩,?_⟩,fun h => ⟨⟨_,hopt⟩,?_⟩,?_⟩
  · rintro _ ⟨q,rfl⟩
    exact if e : lift q = star w p then (eq q e).ge else ((cmp q e).1 h).le
  · rintro _ ⟨q,rfl⟩
    exact if e : lift q = star w p then (eq q e).le else ((cmp q e).2 h).le
  · intro q h i
    by_cases e : lift q = star w p
    · exact congrArg (fun L : Info.Law I => L.p i) e
    rcases lt_or_gt_of_ne hne with hr'|hr'
    · exact ((cmp q e).2 hr').ne h |>.elim
    · exact ((cmp q e).1 hr').ne' h |>.elim

theorem low_factor (hr : r ≤ -1) : ∃ i, (∀ j, w.a j ≤ w.a i) ∧
    IsLUB (Set.range (bound w r)) (w.a i) := by
  obtain ⟨j,hj⟩ := w.live
  obtain ⟨i,_,hi⟩ := exists_max_image univ w.a ⟨j,mem_univ _⟩
  refine ⟨i,fun j => hi j (mem_univ _),?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    calc
      _ ≤ ∑ j, w.a i * q j := by
        refine sum_le_sum fun j _ => mul_le_mul (hi j (mem_univ _)) ?_
          (rpow_nonneg (q.pos j).le _) (w.nn _)
        exact rpow_le_self_of_le_one (q.pos j).le
          ((single_le_sum (s:=univ) (f:=q.mass) (fun j _ => (q.pos j).le) (mem_univ j)).trans_eq q.total)
          (by linarith)
      _ = _ := by rw [← mul_sum,q.total,mul_one]
  · intro x hx
    let b := normalize (fun _ : I => 1) (fun _ => one_pos) ⟨i⟩
    let f (t : ℝ) (j : I) := t * b j + (1-t) * (if j = i then 1 else 0)
    have he : Continuous (fun t => ∑ j, w.a j * (f t j) ^ (-r)) := by
      refine continuous_finset_sum _ fun j _ => continuous_const.mul ?_
      have h : Continuous (fun t => f t j) :=
        (continuous_id.mul continuous_const).add ((continuous_const.sub continuous_id).mul continuous_const)
      exact h.rpow_const (fun _ => Or.inr (by linarith))
    have hl := he.continuousAt (x:=0) |>.continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
    have h0 : (∑ j, w.a j * (f 0 j)^(-r)) = w.a i := by
      rw [sum_eq_single_of_mem i (mem_univ i)]
      · simp [f]
      · intro j _ hji
        simp [f,hji,zero_rpow (show -r ≠ 0 by linarith)]
    rw [h0] at hl
    refine le_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t ht ht'
    let q : Law I := ⟨f t,fun j => add_pos_of_pos_of_nonneg (mul_pos ht (b.pos j))
      (mul_nonneg (sub_nonneg.mpr (le_of_lt ht')) (by split <;> norm_num)),by
        simp [f,sum_add_distrib,← mul_sum,b.total]⟩
    exact hx ⟨q,rfl⟩

def join (u : Weights J) : Weights (I ⊕ J) where
  a := Sum.elim w.a u.a
  nn i := by cases i;exact w.nn _; exact u.nn _
  live := by obtain ⟨i,h⟩ := w.live;exact ⟨.inl i,h⟩

def unit (t : ℝ) (ht : 0 < t) : Weights Unit :=
  ⟨fun _ => t,fun _ => ht.le,⟨(),ht⟩⟩

lemma scale (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) :
    normP (unit t ht) p = t := by
  simp [normP,S,unit,rpow_rpow_inv ht.le hp]

lemma unit_scale (hp : p ≠ 0) {t : ℝ} (ht : 0 < t) :
    logb 2 (normP (unit t ht) p) = logb 2 t := by rw [scale hp ht]

lemma concatenate (u : Weights J) (hp : p ≠ 0) :
    normP (join w u) p = (normP w p ^ p + S u p) ^ (1/p) := by
  unfold normP
  rw [one_div,rpow_inv_rpow (S_pos _ _).le hp]
  simp [join,S,Fintype.sum_sum_type]

theorem substitute (u : Weights J) (hp : p ≠ 0) :
    normP (join w u) p = normP (join (unit (normP w p) (norm_pos w p)) u) p := by
  rw [concatenate w u hp,concatenate _ u hp,scale hp]

theorem order {B : Type} [Fintype B] (b : Weights B) (u : Weights J) (hp : 0 < p) :
    normP (join w u) p ≤ normP (join b u) p ↔ normP w p ≤ normP b p := by
  rw [concatenate w u hp.ne',concatenate b u hp.ne']
  have h₁ := norm_pos w p
  have h₂ := norm_pos b p
  have h₃ := S_pos u p
  rw [rpow_le_rpow_iff (by positivity) (by positivity) (one_div_pos.mpr hp),add_le_add_iff_right,
    rpow_le_rpow_iff h₁.le h₂.le hp]

def ones : Weights Bool := ⟨fun _ => 1,fun _ => one_pos.le,⟨true,one_pos⟩⟩

lemma equal_factor (r : ℝ) :
    normP ones (1/(1+r)) = 2^(1+r) ∧ ∀ i, (star ones (1/(1+r))).p i = 1/2 := by
  simp [ones,star,normP,S,one_add_one_eq_two]

lemma equal_share (hr : -1 < r) (hne : r ≠ 0) (q : Law Bool)
    (h : bound ones r q = 2^(1+r)) : ∀ i, q i = 1/2 := by
  obtain ⟨he,hp⟩ := equal_factor r
  intro i
  exact ((factor ones (fun _ => one_pos) hr hne).2.2.2 q (h.trans he.symm) i).trans (hp i)

end Info.Rank.Allocation
