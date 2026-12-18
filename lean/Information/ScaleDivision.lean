import Information.ScaleListTarget

noncomputable section
open Finset Real Filter Topology Algebra
open scoped Classical
namespace Info.Scale

theorem scalar_supplement {X : Type*} (ge : X → X → Prop) (prod : X → X → X)
    (c : X → ℝ) (ho : ∀ A B, ge A B ↔ c B ≤ c A)
    (ha : ∀ A B, c (prod A B) = c A + c B) (A B D : X) :
    (ge (prod A D) B ↔ c B - c A ≤ c D) ∧
    (ge (prod A D) (prod A B) ↔ ge D B) := by
  simp only [ho,ha]
  constructor <;> constructor <;> intro h <;> linarith

def seriesProduct (A B : SeriesChan) : SeriesChan := fun n => times (A n) (B n)

theorem First.product {A B : SeriesChan} (h : First A B) (C : SeriesChan) :
    First (seriesProduct A C) (seriesProduct B C) := by
  obtain ⟨d,hd,he⟩ := h
  refine ⟨d,hd,squeeze_zero (fun n => err_nn _ _) (fun n => ?_) he⟩
  apply le_trans _ (product_loss (tag (A n) (d n)) (B n) (C n))
  apply err_anti _ (times (B n) (C n))
  apply (Algebra.cls_le).mp
  rw [seriesProduct,← Algebra.cls_mul,← Algebra.tag_mul,← Algebra.tag_mul,← Algebra.cls_mul,
    mul_right_comm]

theorem add_floor_bits {R S : ℝ} (hr : 0 ≤ R) (hs : 0 ≤ S) (n : ℕ) :
    ⌊(n:ℝ)*R⌋₊ + ⌊(n:ℝ)*S⌋₊ ≤ ⌊(n:ℝ)*(R+S)⌋₊ ∧
    ⌊(n:ℝ)*(R+S)⌋₊ ≤ ⌊(n:ℝ)*R⌋₊ + ⌊(n:ℝ)*S⌋₊ + 1 := by
  have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hr)
  have h2 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hs)
  have h3 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (add_nonneg hr hs))
  constructor
  · exact Nat.le_floor (by push_cast; linarith)
  · have hh : ⌊(n:ℝ)*(R+S)⌋₊ < ⌊(n:ℝ)*R⌋₊ + ⌊(n:ℝ)*S⌋₊ + 2 :=
      (Nat.cast_lt (α:=ℝ)).mp (by
        push_cast
        linarith [Nat.lt_floor_add_one ((n:ℝ)*R),Nat.lt_floor_add_one ((n:ℝ)*S)])
    omega

theorem ref_product {R S : ℝ} (hr : 0 ≤ R) (hs : 0 ≤ S) :
    FirstEquiv (seriesProduct (ref R) (ref S)) (ref (R+S)) := by
  have he (n : ℕ) : equiv (seriesProduct (ref R) (ref S) n)
      (J (powTwo (⌊(n:ℝ)*R⌋₊ + ⌊(n:ℝ)*S⌋₊))) := by
    have hh (a b : ℕ) : powTwo (a+b) = powTwo a * powTwo b := by
      apply PNat.eq; simp [powTwo,pow_add]
    rw [hh]
    exact eqv_trans (times_tag _ _) (tag_link _ _)
  constructor
  · apply perfect (fun _ => 1) (by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    intro n
    apply le_trans _ (tag_mono _ (he n).2)
    apply label_capacity
    change 2^⌊(n:ℝ)*(R+S)⌋₊ ≤ 2^1 * 2^(⌊(n:ℝ)*R⌋₊ + ⌊(n:ℝ)*S⌋₊)
    rw [mul_comm (2^1:ℕ),← pow_add]
    exact Nat.pow_le_pow_right (by decide) (add_floor_bits hr hs n).2
  · apply first_of_le
    intro n
    apply (he n).1.trans
    exact (J_ord _ _).mpr (Nat.pow_le_pow_right (by decide : 0 < 2) (add_floor_bits hr hs n).1)

theorem iid_ref (A : Chan) {R : ℝ} (hr : 0 ≤ R) :
    FirstEquiv (seriesProduct (iid A) (ref R)) (ref (capacity A + R)) :=
  ⟨((iid_first A).1.product _).trans (ref_product (capacity_nn A) hr).1,
    (ref_product (capacity_nn A) hr).2.trans ((iid_first A).2.product _)⟩

theorem capacity_product (A B : Chan) : capacity (times A B) = capacity A + capacity B :=
  (Real.rpow_right_inj zero_lt_two one_lt_two.ne').mp
    (by rw [rpow_add zero_lt_two];exact Dp_product A B zero_lt_one)

theorem iid_product (A B : Chan) : FirstEquiv (seriesProduct (iid A) (iid B)) (iid (times A B)) := by
  have he (n : ℕ) : equiv (times (iid A n) (iid B n)) (iid (times A B) n) := by
    apply Algebra.cls_eq.mp
    induction n with
    | zero => simpa [iid,← Algebra.cls_mul,← Algebra.one_ref]
    | succ n ih =>
      rw [← Algebra.cls_mul] at ih
      simp only [iid,← Algebra.cls_mul,← ih]
      ring
  exact ⟨first_of_le fun n => (he n).2,first_of_le fun n => (he n).1⟩

theorem memoryless_supplement (A B D : Chan) :
    (First (seriesProduct (iid A) (iid D)) (iid B) ↔ capacity B - capacity A ≤ capacity D) ∧
    (First (seriesProduct (iid A) (iid D)) (seriesProduct (iid A) (iid B)) ↔
      First (iid D) (iid B)) := by
  have he := scalar_supplement (fun X Y => First (iid X) (iid Y)) times capacity
    capacity_order capacity_product A B D
  rw [← he.1,← he.2]
  obtain ⟨h1,h2⟩ := iid_product A D
  obtain ⟨h3,h4⟩ := iid_product A B
  exact ⟨⟨h2.trans,h1.trans⟩,⟨fun h => h2.trans (h.trans h3),fun h => h1.trans (h.trans h4)⟩⟩

def gapRate (A B : Chan) := max 0 (capacity B - capacity A)
def repeatSize (A B : Chan) : ℕ+ := ⟨⌈(2:ℝ)^gapRate A B⌉₊,Nat.ceil_pos.mpr (by positivity)⟩

theorem ref_supplement (A B : Chan) {R : ℝ} (hr : 0 ≤ R) :
    First (seriesProduct (iid A) (ref R)) (iid B) ↔ gapRate A B ≤ R := by
  have he : First (seriesProduct (iid A) (ref R)) (iid B) ↔
      First (ref (capacity A + R)) (ref (capacity B)) :=
    ⟨fun h => (iid_ref A hr).2.trans (h.trans (iid_first B).1),
      fun h => (iid_ref A hr).1.trans (h.trans (iid_first B).2)⟩
  rw [he,ref_order (add_nonneg (capacity_nn _) hr) (capacity_nn _),gapRate,
    max_le_iff,and_iff_right hr]
  constructor <;> intro h <;> linarith

theorem capacity_ref (m : ℕ+) : capacity (J m) = bits m.val :=
  (Real.rpow_right_inj zero_lt_two one_lt_two.ne').mp (by
    rw [bits,rpow_logb zero_lt_two one_lt_two.ne' (Nat.cast_pos.mpr m.pos)]
    exact Dp_ref m zero_lt_one)

theorem repeat_supplement (A B : Chan) (m : ℕ+) :
    First (seriesProduct (iid A) (iid (J m))) (iid B) ↔ repeatSize A B ≤ m := by
  rw [(memoryless_supplement _ _ _).1,capacity_ref]
  change _ ↔ ⌈(2:ℝ)^gapRate A B⌉₊ ≤ m.val
  rw [Nat.ceil_le,← Real.le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.mpr m.pos),
    gapRate,max_le_iff,and_iff_right (show 0 ≤ Real.logb 2 m.val from bits_nonneg m)]
  rfl

theorem least_supplements (A B : Chan) :
    IsLeast {R : ℝ | 0 ≤ R ∧ First (seriesProduct (iid A) (ref R)) (iid B)} (gapRate A B) ∧
    IsLeast {r : ℝ | ∃ m : ℕ+, r = bits m.val ∧
      First (seriesProduct (iid A) (iid (J m))) (iid B)} (bits (repeatSize A B).val) := by
  have h : 0 ≤ gapRate A B := le_max_left _ _
  refine ⟨⟨⟨h,(ref_supplement A B h).mpr le_rfl⟩,fun _ h => (ref_supplement A B h.1).mp h.2⟩,
    ⟨⟨_,rfl,(repeat_supplement _ _ _).mpr le_rfl⟩,?_⟩⟩
  rintro _ ⟨m,rfl,hm⟩
  exact bits_le.mpr ((repeat_supplement A B m).mp hm)

end Info.Scale
