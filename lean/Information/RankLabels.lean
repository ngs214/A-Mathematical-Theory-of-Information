import Information.RankEqualityLaw
import Information.RankMark
import Information.Moments
import Information.ScaleSibson

/-! Conditioning a uniform label code and transporting the exact rank order
    to the positive posterior support. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Scale
open scoped Classical Topology
variable {M : ℕ+} (A : Chan) (e : Fin M → A.X)

def uniformLabel (M : ℕ+) : Law (Fin M) where
  mass := (Scale.uniform M).p
  pos _ := inv_pos.mpr (Nat.cast_pos.mpr M.pos)
  total := (Scale.uniform M).total

def codeChannel (i : Fin M) := A.W (e i)

abbrev yLaw := output (uniformLabel M) (codeChannel A e)
abbrev Ypos := {y // 0 < (yLaw A e).p y}
abbrev posY := restrictLaw (yLaw A e)
def iLaw (y : Ypos A e) : Info.Law (Fin M) where
  p := posterior (uniformLabel M).mass (codeChannel A e) y.1
  nonneg := (posterior_simplex (uniformLabel M) (codeChannel A e) y.1 y.2.ne').1
  total := posterior_total (uniformLabel M) (codeChannel A e) y.1 y.2.ne'
abbrev Ipos (y : Ypos A e) := {i // 0 < (iLaw A e y).p i}
abbrev posI (y : Ypos A e) := restrictLaw (iLaw A e y)

lemma disintegrate_code (g : Fin M → A.Y → ℝ) :
    avg (codeLaw A e) (fun a => g a.1 a.2) =
    (posY A e).mean fun y => (posI A e y).mean fun i => g i.1 y.1 := by
  have inner (y : Ypos A e) :
      (posI A e y).mean (fun i => g i.1 y.1) =
      ∑ i, posterior (uniformLabel M).mass (codeChannel A e) y.1 i * g i y.1 :=
    support_sum (iLaw A e y) (fun i => g i y.1)
  simp_rw [inner]
  refine Eq.trans ?_ (support_sum (yLaw A e)
    (fun y => ∑ i, posterior (uniformLabel M).mass (codeChannel A e) y i * g i y)).symm
  rw [avg, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  exact congrArg (fun c => c * g i y)
    (mass_post (source_nn (uniformLabel M)) (codeChannel A e) y i).symm

lemma col_post (y : Ypos A e) (i : Fin M) :
    (posY A e) y * (iLaw A e y).p i = (M.val:ℝ)⁻¹ * col A e y.1 i :=
  mass_post (source_nn (uniformLabel M)) (codeChannel A e) y.1 i

lemma post_mono (y : Ypos A e) {i j : Fin M}
    (h : ord (col A e y.1) i ≤ ord (col A e y.1) j) :
    (iLaw A e y).p j ≤ (iLaw A e y).p i := by
  apply (mul_le_mul_iff_of_pos_left ((posY A e).pos y)).mp
  rw [col_post,col_post]
  exact mul_le_mul_of_nonneg_left (ord_anti _ h) (by positivity)

lemma ord_mem (y : Ypos A e) (i : Ipos A e y) :
    (ord (col A e y.1) i.1).val < Fintype.card (Ipos A e y) := by
  let E := ord (col A e y.1)
  let f : ↥(Iic (E i.1)) → Ipos A e y := fun k =>
    ⟨E.symm k.1, i.2.trans_le (post_mono A e y (by
      change E (E.symm k.1) ≤ E i.1
      rw [E.apply_symm_apply]
      exact mem_Iic.mp k.2))⟩
  have h := Fintype.card_le_of_injective f fun i j he =>
    Subtype.ext (E.symm.injective (congrArg (fun x : Ipos A e y => x.1) he))
  rw [Fintype.card_coe, Fin.card_Iic] at h
  exact h

def codeSorted (y : Ypos A e) : Sorted (posI A e y).mass := by
  let f : Ipos A e y → Fin (Fintype.card (Ipos A e y)) := fun i =>
    ⟨(ord (col A e y.1) i.1).val,ord_mem A e y i⟩
  have hi : Function.Injective f := fun i j he => Subtype.ext
    ((ord (col A e y.1)).injective (Fin.ext (congrArg (fun x : Fin (Fintype.card (Ipos A e y)) => x.val) he)))
  let E := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,(Fintype.card_fin _).symm⟩)
  exact ⟨E,fun h => post_mono A e y h⟩

lemma code_rank (y : Ypos A e) (i : Ipos A e y) :
    (codeSorted A e y).rank i = Scale.G A e i.1 y.1 := by
  change ((ord (col A e y.1) i.1).val:ℝ) + 1 = _
  simp [Scale.G]

lemma rank_code_mean (f : ℝ → ℝ) (hf : Increasing f) :
    avg (codeLaw A e) (fun a => f (Scale.G A e a.1 a.2)) =
    (posY A e).mean (fun y => (posI A e y).mean (fun i => f (G (posI A e y) i))) := by
  rw [disintegrate_code A e (fun i y => f (Scale.G A e i y))]
  apply congrArg (posY A e).mean
  funext y
  rw [← rank_eq _ (codeSorted A e y) _ hf]
  simp only [code_rank]

end Info.Rank
