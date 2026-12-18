import Information.ScaleList
import Mathlib.Algebra.Order.Ring.Pow

noncomputable section
open Finset
open scoped Classical
namespace Info.Scale

theorem greedy_power (A : Chan) (D : Task A.X A.Y) (l : ℕ+)
    (h0 : 0 ≤ blind A D) (h1 : blind A D ≤ 1) :
    dot D.matrix A.W * (1 - blind A D)^(l.val-1) ≤ pm A l := by
  obtain ⟨e,d,he⟩ := greedy A D h1 l
  apply le_trans _ ((pm_best A l).2 e d)
  apply (le_div_iff₀ (Nat.cast_pos.mpr l.pos : (0:ℝ) < _)).mpr
  apply le_trans _ he
  have hp : 0 ≤ dot D.matrix A.W := sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (D.nonneg _ _) ((A.W x).nonneg y)
  rw [mul_assoc,mul_comm ((1-blind A D)^(l.val-1))]
  apply mul_le_mul_of_nonneg_left _ hp
  calc
    _ = ∑ _ ∈ range l.val, (1 - blind A D)^(l.val-1) := by simp
    _ ≤ _ := sum_le_sum fun i hi => pow_le_pow_of_le_one (sub_nonneg.mpr h1)
      (sub_le_self 1 h0) (Nat.le_sub_one_of_lt (mem_range.mp hi))

theorem lists_power (A : Chan) (M l : ℕ+) (L : ℕ) (hL : L ≤ M.val) :
    lists A M L * (1 - L / (M.val:ℝ))^(l.val-1) ≤ pm A l := by
  obtain ⟨e,he⟩ := (lists_best A M L).1
  let D := keep A e L
  let B := encoded A e
  let T : Task B.X B.Y := listTask A D
  have hu : blind B T ≤ L / (M.val:ℝ) := by
    simpa only [PNat.val_ofNat,Nat.cast_one,one_mul] using label_budget D (keep_card A e L) 1
  have hp : 0 ≤ blind B T := (sum_nonneg fun x _ => T.nonneg x (Classical.choice B.ny)).trans
    (blind_col B T _)
  have hq : (L:ℝ) / M.val ≤ 1 := (div_le_one (Nat.cast_pos.mpr M.pos)).mpr (Nat.cast_le.mpr hL)
  apply le_trans _ (show pm B l ≤ pm A l from value_mono (encoded_le A e) _)
  apply le_trans _ (greedy_power B T l hp (hu.trans hq))
  have hh : lists A M L = dot T.matrix B.W := he.trans (list_dot A e D).symm
  rw [← hh]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hq)
    (sub_le_sub_left hu _) _) (list_unit _ _ _).1

theorem lists_single (A : Chan) (M l : ℕ+) (L : ℕ) (hL : L ≤ M.val) :
    lists A M L - ((l.val:ℝ)-1) * (L / (M.val:ℝ)) ≤ pm A l := by
  apply le_trans _ (lists_power A M l L hL)
  have hq : (L:ℝ) / M.val ≤ 1 := (div_le_one (Nat.cast_pos.mpr M.pos)).mpr (Nat.cast_le.mpr hL)
  have he := one_add_mul_le_pow (show -2 ≤ -((L:ℝ)/M.val) by linarith) (l.val-1)
  rw [Nat.cast_sub l.pos, Nat.cast_one, ← sub_eq_add_neg] at he
  apply le_trans _ (mul_le_mul_of_nonneg_left he (list_unit A M L).1)
  have hn : 0 ≤ ((l.val:ℝ)-1) * (L / (M.val:ℝ)) :=
    mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr l.pos)) (by positivity)
  linarith [mul_le_of_le_one_left hn (list_unit A M L).2]

theorem replicate (A : Chan) (M m : ℕ+) (L d : ℕ) (hM : M.val = m.val*d) (hd : d ≤ L) :
    pm A m ≤ lists A M L := by
  obtain ⟨e,g,h⟩ := (pm_best A m).1
  let σ : Fin m × Fin d ≃ Fin M := Fintype.equivOfCardEq (by simp [hM])
  let f (i : Fin M) := e (σ.symm i).1
  let b (y : A.Y) (j : Fin d) := σ (g y,j)
  have hb (y : A.Y) : Function.Injective (b y) :=
    fun i j h => (Prod.mk.inj (σ.injective h)).2
  let D (y : A.Y) := univ.image (b y)
  have hc (y : A.Y) : (D y).card ≤ L := by
    unfold D
    rw [card_image_of_injective _ (hb y),card_univ,Fintype.card_fin]
    exact hd
  apply le_trans _ ((lists_best A M L).2 f D hc)
  have he (y : A.Y) : (∑ i ∈ D y, col A f y i) = (A.W (e (g y))).p y * d := by
    unfold D
    rw [sum_image (hb y).injOn]
    simp [col,f,b,mul_comm]
  rw [h,listHit,hit]
  simp_rw [he]
  rw [← sum_mul]
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr m.pos) (Nat.cast_pos.mpr M.pos)).mpr
  rw [hM,Nat.cast_mul]
  exact le_of_eq (by ring)

end Info.Scale
