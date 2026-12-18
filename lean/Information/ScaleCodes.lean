import Information.First
import Information.ScaleOps
import Information.Orbit

noncomputable section
open Finset
open scoped Classical
namespace Info.Scale

def pm (A : Chan) (m : ℕ+) := H A.W (Symmetry.supportReward (idChan (Fin m)))
def simErr (A : Chan) (n : ℕ+) := loss 1 (J n).W A.W
def hit (A : Chan) (m : ℕ+) (e : Fin m → A.X) (d : A.Y → Fin m) :=
  (∑ y, (A.W (e (d y))).p y) / m.val

theorem pm_gain (A : Chan) (m : ℕ+) (e : Fin m → A.X) (d : A.Y → Fin m) :
    gain A (Symmetry.supportReward (idChan (Fin m))) e d = hit A m e d := by
  unfold gain hit avg
  rw [sum_comm,Finset.sum_div]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single (d y)]
  · simp [Symmetry.supportReward,idChan,Law.pure,Info.uniform,div_eq_mul_inv]
  · intro i _ hi
    simp [Symmetry.supportReward,idChan,Law.pure,hi]
  · simp

theorem pm_best (A : Chan) (m : ℕ+) :
    (∃ e d, pm A m = hit A m e d) ∧ (∀ e d, hit A m e d ≤ pm A m) := by
  obtain ⟨e,d,h⟩ := achieve A (Symmetry.supportReward (idChan (Fin m)))
  exact ⟨⟨e,d,h.trans (pm_gain _ _ _ _)⟩,fun e d =>
    (pm_gain A m e d).ge.trans (gain_le A _ _ _)⟩

theorem pm_count (A : Chan) (m : ℕ+) :
    pm A m ≤ Fintype.card A.Y / (m.val:ℝ) := by
  obtain ⟨e,d,h⟩ := (pm_best A m).1
  rw [h]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _ : A.Y, (1:ℝ) := by
      apply sum_le_sum
      intro y _
      let p := A.W (e (d y))
      exact (single_le_sum (f:=p.p) (fun i _ => p.nonneg i) (mem_univ y)).trans_eq p.total
    _ = _ := by simp

theorem pm_unit (A : Chan) (m : ℕ+) : pm A m ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨e,d,h⟩ := (pm_best A m).1
  constructor
  · rw [h]
    exact div_nonneg (sum_nonneg fun _ _ => Law.nonneg _ _) (Nat.cast_nonneg _)
  · rw [h,← pm_gain,gain_eq]
    let F := Symmetry.supportReward (idChan (Fin m))
    apply le_trans _ (Symmetry.reward_norm (idChan (Fin m)))
    apply sum_le_sum
    intro x _
    simpa [mul_comm] using (play A.W (e,d) x).avg_le (F x) (le_peak _)

def idSym (X : Type) [Fintype X] : Symmetry (idChan X) (Equiv.Perm X) where
  row := id
  col := id
  rows _ _ _ := rfl
  cols _ _ _ := rfl
  preserve g x y := by simp [idChan,Law.pure]
  orbit x y z w hx hz := by
    have hxy : x = y := by by_contra h; simp [idChan,Law.pure,h] at hx
    have hzw : z = w := by by_contra h; simp [idChan,Law.pure,h] at hz
    subst y w
    exact ⟨Equiv.swap x z,Equiv.swap_apply_left _ _,Equiv.swap_apply_left _ _⟩

theorem pm_loss (A : Chan) (m : ℕ+) : loss 1 A.W (J m).W = 1 - pm A m := by
  change 1 - overlap 1 A.W (idChan (Fin m)) = _
  rw [(idSym _).orbit_overlap A.W 1 one_pos,one_mul]
  change 1 - min 1 (pm A m) = _
  rw [min_eq_right (pm_unit A m).2]

theorem pm_antitone (A : Chan) : Antitone (pm A) := by
  intro n m h
  have ht := triangle A (J m) (J n)
  rw [(err_zero _ _).mpr ((J_ord _ _).mpr h)] at ht
  unfold err at ht
  rw [pm_loss,pm_loss] at ht
  linarith

theorem pm_one (A : Chan) : pm A 1 = 1 := by
  have h : J 1 ≤ A := (lower_iff _ _).mpr (show 1 ≤ (a A).val from (a A).pos)
  have ht := (loss_zero _ _).mpr (show Sim A.W (J 1).W from h)
  rw [pm_loss] at ht
  linarith

theorem code_lower (A : Chan) (m n : ℕ+) :
    pm A m - n.val / (m.val:ℝ) ≤ simErr A n := by
  have ht := triangle (J n) A (J m)
  have hc := pm_count (J n) m
  change pm (J n) m ≤ Fintype.card (Fin n) / (m.val:ℝ) at hc
  rw [Fintype.card_fin] at hc
  unfold err at ht
  rw [pm_loss,pm_loss] at ht
  unfold simErr
  linarith

end Info.Scale
