import Information.ScaleCodes
import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.BigOperators.Intervals

/-! Finite greedy code for a decision task. Adding a new codeword costs
no more than the excess of the old maximum over its new likelihood. -/
noncomputable section
open Finset
open scoped Classical
namespace Info.Scale

def geom (t : ℝ) (n : ℕ) := ∑ j ∈ range n, t^j

theorem geom_mul (t : ℝ) (n : ℕ) : geom t n * (1-t) = 1 - t^n :=
  geom_sum_mul_neg _ _

theorem geom_succ (t : ℝ) (n : ℕ) : geom t (n+1) = 1 + t * geom t n := by
  have he := geom_mul t n
  unfold geom at *
  rw [sum_range_succ]
  linarith

theorem geom_middle (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ((2*n+1 : ℕ) : ℝ) * t^n ≤ geom t (2*n+1) := by
  have hs (i : ℕ) (hi : i ∈ range (2*n+1)) : 2*t^n ≤ t^i + t^(2*n-i) := by
    have ha := mem_range.mp hi
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have he : t^i * t^(2*n-i) = (t^n)^2 := by
      rw [← pow_add,Nat.add_sub_of_le (by omega),← pow_mul,Nat.mul_comm]
    nlinarith [sq_nonneg (t^i - t^(2*n-i))]
  have hg := sum_le_sum hs
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at hg
  have he := sum_range_reflect (fun j => t^j) (2*n+1)
  simp only [Nat.add_sub_cancel] at he
  unfold geom
  rw [he] at hg
  linarith

theorem geom_slope (n : ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) :
    a^n * geom t n ≤ t^n * geom a n := by
  simp only [geom,mul_sum]
  apply sum_le_sum
  intro j hj
  have h := (mem_range.mp hj).le
  have hh := pow_le_pow_left₀ ha ht (n-j)
  calc
    _ = a^(n-j) * (a^j * t^j) := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel h]
    _ ≤ t^(n-j) * (a^j * t^j) := mul_le_mul_of_nonneg_right hh
      (mul_nonneg (pow_nonneg ha _) (pow_nonneg (ha.trans ht) _))
    _ = _ := by rw [mul_comm (a^j),← mul_assoc,← pow_add,Nat.sub_add_cancel h]

theorem geom_price (n : ℕ) {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (hub : u ≤ 1-a) :
    a^n ≤ (a^n + geom a n * u) * (1-u)^n := by
  have hh := mul_le_mul_of_nonneg_right (geom_slope n ha (show a ≤ 1-u by linarith)) hu
  have he := geom_mul (1-u) n
  rw [sub_sub_cancel] at he
  calc
    _ = a^n * (1-u)^n + a^n * (geom (1-u) n * u) := by rw [he]; ring
    _ ≤ _ := by linarith

variable (A : Chan) (D : Task A.X A.Y)

def blind := H (J 1).W D.matrix

theorem blind_col (y : A.Y) : (∑ x, D.matrix x y) ≤ blind A D := by
  let C : Channel A.X A.Y := fun _ => Law.pure y
  have hc : Sim (J 1).W C := by
    change Sim (idChan (Fin (1:ℕ+))) C
    apply sim_pure (fun _ => 0) (fun _ => y)
    intro x z
    rw [map_id]
    rfl
  simpa [dot,C,Law.pure,mul_ite,blind] using through D.matrix hc

theorem task_bound : dot D.matrix A.W ≤ 1 := by
  apply le_trans _ D.norm
  apply sum_le_sum
  intro x _
  simpa only [mul_comm] using (A.W x).avg_le (D.matrix x) (le_peak _)

theorem greedy_step (w : A.Y → ℝ) (hw : ∀ y, 0 ≤ w y) :
    ∃ i, dot D.matrix A.W + (1 - blind A D) * (∑ y, w y) ≤
      ∑ y, max ((A.W i).p y) (w y) := by
  let z (i : A.X) (y : A.Y) := max ((A.W i).p y) (w y)
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => ∑ y, z i y) univ_nonempty
  refine ⟨i,le_trans ?_ (D.prior.avg_le _ (fun x => hi x (mem_univ _)))⟩
  unfold dot
  rw [sum_comm,mul_sum,← sum_add_distrib]
  simp only [mul_sum]
  rw [sum_comm (f := fun i y => D.prior.p i * z i y)]
  apply sum_le_sum
  intro y _
  have hh := mul_le_mul_of_nonneg_right (blind_col A D y) (hw y)
  calc
    _ ≤ (∑ x, D.matrix x y * (A.W x).p y) +
        ((1:ℝ) - ∑ x, D.matrix x y) * w y := by linarith
    _ = ∑ x, (D.matrix x y * (A.W x).p y + (D.prior.p x - D.matrix x y) * w y) := by
      rw [sum_add_distrib,← sum_mul,sum_sub_distrib,D.prior.total]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      have hb : D.matrix x y ≤ D.prior.p x :=
        mul_le_of_le_one_right (D.prior.nonneg _) (D.bound x y).2
      have hs := mul_le_mul_of_nonneg_left (show (A.W x).p y ≤ z x y from le_max_left _ _)
        (D.nonneg x y)
      have ht := mul_le_mul_of_nonneg_left (show w y ≤ z x y from le_max_right _ _)
        (sub_nonneg.mpr hb)
      linarith

theorem greedy (hu : blind A D ≤ 1) (m : ℕ+) :
    ∃ (e : Fin m → A.X) (d : A.Y → Fin m),
      dot D.matrix A.W * geom (1-blind A D) m.val ≤ ∑ y, (A.W (e (d y))).p y := by
  induction m using PNat.recOn with
  | one =>
    obtain ⟨i,h⟩ := greedy_step A D (fun _ => 0) (fun _ => le_rfl)
    refine ⟨fun _ => i,fun _ => 0,?_⟩
    simpa [geom,PNat.val_ofNat, max_eq_left (Law.nonneg _ _)] using h
  | succ n ih =>
    obtain ⟨e,d,he⟩ := ih
    let w (y : A.Y) := (A.W (e (d y))).p y
    obtain ⟨i,h⟩ := greedy_step A D w (fun y => Law.nonneg _ _)
    let e' : Fin (n.val+1) → A.X := Fin.cons i e
    let d' : A.Y → Fin (n.val+1) :=
      fun y => if (A.W i).p y ≤ w y then (d y).succ else 0
    refine ⟨e',d',?_⟩
    have hf (y : A.Y) : (A.W (e' (d' y))).p y = max ((A.W i).p y) (w y) := by
      unfold d'
      split
      · next hy => rw [max_eq_right hy]; simp [e',w]
      · next hy => rw [max_eq_left (le_of_not_ge hy)]; simp [e']
    change dot _ _ * geom _ (n.val+1) ≤ _
    rw [geom_succ]
    simp only [hf]
    apply le_trans _ h
    have hh := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu)
    unfold w
    linarith

theorem code_geometric (hu : blind A D ≤ 1) (n : ℕ+) :
    dot D.matrix A.W * (1-blind A D)^n.val ≤ pm A (2*n+1) := by
  obtain ⟨e,d,he⟩ := greedy A D hu (2*n+1)
  apply le_trans _ ((pm_best A _).2 e d)
  apply (le_div_iff₀ (Nat.cast_pos.mpr (2*n+1 : ℕ+).pos : (0:ℝ) < _)).mpr
  apply le_trans _ he
  have hp : 0 ≤ dot D.matrix A.W := sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (D.nonneg _ _) ((A.W x).nonneg y)
  rw [mul_assoc,mul_comm ((1 - blind A D)^n.val)]
  exact mul_le_mul_of_nonneg_left (geom_middle _ (sub_nonneg.mpr hu) n.val) hp

end Info.Scale
