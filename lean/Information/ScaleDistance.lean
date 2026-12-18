import Information.ScaleCancel
import Information.ScoreLowerBranch

noncomputable section
open Finset
open scoped Classical
namespace Info.Scale

def decisions (P : ℕ → Prop) (f : (X U : Type) → [Fintype X] → [Fintype U] →
    [Nonempty U] → (X → U → ℝ) → ℝ) : Set ℝ :=
  {v | ∃ (X U : Type) (_ : Fintype X) (_ : Fintype U) (_ : Nonempty U)
    (F : X → U → ℝ), P (Fintype.card X) ∧ (∀ x u, 0 ≤ F x u) ∧ N F ≤ 1 ∧
    v = f X U F}

def discrepancies (r : ℕ) (A B : Chan) :=
  decisions (· ≤ r) fun _ _ _ _ _ F => |value A F - value B F|
def dr (r : ℕ) (A B : Chan) := sSup (discrepancies r A B)

variable (r : ℕ) (A B C D : Chan) {X U : Type} [Fintype X] [Fintype U] [Nonempty U]
    (F : X → U → ℝ)

theorem range_value (hf : ∀ x u, 0 ≤ F x u) : value A F ∈ Set.Icc 0 (N F) := by
  obtain ⟨e,d,h⟩ := achieve A F
  rw [h]
  exact ⟨sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Law.nonneg _ _) (hf _ _),
    sum_le_sum fun x _ => (A.W (e x)).avg_le _ fun y => le_peak (F x) _⟩

theorem dr_bdd : BddAbove (discrepancies r A B) := by
  refine ⟨1,?_⟩
  rintro _ ⟨X,U,fx,fu,nu,F,_,hf,hn,rfl⟩
  obtain ⟨ha,ha'⟩ := range_value A F hf
  obtain ⟨hb,hb'⟩ := range_value B F hf
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem zero_gap : 0 ∈ discrepancies r A B :=
  ⟨Empty,Unit,inferInstance,inferInstance,inferInstance,fun _ _ => 0,by simp,by simp,
    by simp [N],by
      obtain ⟨e,d,h⟩ := achieve A (fun _ : Empty => fun _ : Unit => (0:ℝ))
      obtain ⟨f,g,k⟩ := achieve B (fun _ : Empty => fun _ : Unit => (0:ℝ))
      dsimp only
      rw [h,k];simp [gain]⟩

theorem dr_nn : 0 ≤ dr r A B := le_csSup (dr_bdd _ _ _) (zero_gap _ _ _)

theorem dr_comm : dr r A B = dr r B A := by
  unfold dr discrepancies
  simp_rw [abs_sub_comm (value A _) (value B _)]

theorem cost_N (b : ℝ) (hb : 0 ≤ b) : N (fun x y => b * F x y) = b * N F := by
  unfold N
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  apply le_antisymm
  · exact peak_le _ fun u => mul_le_mul_of_nonneg_left (le_peak (F x) u) hb
  · obtain ⟨u,h⟩ := at_peak (F x)
    rw [h]
    exact le_peak (fun y => b * F x y) u

theorem dr_value (hx : Fintype.card X ≤ r) (hf : ∀ x u, 0 ≤ F x u) :
    value A F - value B F ≤ dr r A B * N F := by
  obtain ⟨ha,ha'⟩ := range_value A F hf
  obtain ⟨hb,hb'⟩ := range_value B F hf
  rcases (ha.trans ha').eq_or_lt with h|h
  · rw [← h,mul_zero]
    linarith
  let b := (N F)⁻¹
  have hp := inv_nonneg.mpr h.le
  have he : |value A (fun x u => b * F x u) - value B (fun x u => b * F x u)| ≤ dr r A B :=
    le_csSup (dr_bdd _ _ _) ⟨X,U,_,_,_,_,hx,fun x u => mul_nonneg hp (hf x u),
      by rw [cost_N _ _ hp,inv_mul_cancel₀ h.ne'],rfl⟩
  apply (div_le_iff₀ h).mp
  apply le_trans _ ((le_abs_self _).trans he)
  unfold value
  rw [H_scale _ _ _ hp,H_scale _ _ _ hp,← mul_sub,div_eq_inv_mul]

theorem dr_le {v : ℝ}
    (h : ∀ (X U : Type) [Fintype X] [Fintype U] [Nonempty U] (F : X → U → ℝ),
      Fintype.card X ≤ r → (∀ x u, 0 ≤ F x u) → N F ≤ 1 → |value A F - value B F| ≤ v) :
    dr r A B ≤ v := by
  apply csSup_le ⟨0,zero_gap _ _ _⟩
  rintro _ ⟨X,U,fx,fu,nu,F,hx,hf,hn,rfl⟩
  exact h X U F hx hf hn

theorem plus_gap (hx : Fintype.card X ≤ r) (hf : ∀ x u, 0 ≤ F x u) (hn : N F ≤ 1) :
    value (plus A C) F - value (plus B D) F ≤ max (dr r A B) (dr r C D) := by
  let v := max (dr r A B) (dr r C D)
  have hg : 0 ≤ v := (dr_nn r A B).trans (le_max_left _ _)
  rw [plus_value,plus_value]
  obtain ⟨s,h⟩ := at_peak (fun s : Finset X => value A (rest F s)+value C (rest F sᶜ))
  rw [h]
  apply (sub_le_sub_left (le_peak
    (fun s : Finset X => value B (rest F s) + value D (rest F sᶜ)) s) _).trans
  have hr (s : Finset X) (x : X) (u : U) : 0 ≤ rest F s x u := by
    unfold rest;split <;> simp [hf]
  have hp (s : Finset X) : 0 ≤ N (rest F s) :=
    (range_value A _ (hr s)).1.trans (range_value A _ (hr s)).2
  have h1 := (dr_value r A B _ hx (hr s)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ (dr r C D)) (hp s))
  have h2 := (dr_value r C D _ hx (hr sᶜ)).trans
    (mul_le_mul_of_nonneg_right (le_max_right (dr r A B) _) (hp sᶜ))
  have he := mul_le_of_le_one_right hg ((rest_N F s).le.trans hn)
  unfold v at he
  linarith

theorem dr_plus : dr r (plus A C) (plus B D) ≤ max (dr r A B) (dr r C D) := by
  apply dr_le
  intro X U fx fu nu F hx hf hn
  rw [abs_sub_le_iff]
  exact ⟨plus_gap _ _ _ _ _ F hx hf hn,by
    simpa only [dr_comm r B A,dr_comm r D C] using plus_gap r B A D C F hx hf hn⟩

theorem times_gap (hx : Fintype.card X ≤ r) (hf : ∀ x u, 0 ≤ F x u) (hn : N F ≤ 1) :
    value (times A C) F - value (times B C) F ≤ dr r A B := by
  rw [times_value,times_value]
  obtain ⟨f,hf'⟩ := at_peak (fun f => value A (response C F f))
  rw [hf']
  apply (sub_le_sub_left (le_peak (fun f => value B (response C F f)) f) _).trans
  exact (dr_value _ _ _ _ hx (response_nonneg _ _ hf _)).trans
    (mul_le_of_le_one_right (dr_nn _ _ _) ((response_N _ _ _).le.trans hn))

theorem dr_times : dr r (times A C) (times B D) ≤ dr r A B + dr r C D := by
  apply dr_le
  intro X U fx fu nu F hx hf hn
  have he := value_equiv (times_comm C B) F
  have hg := value_equiv (times_comm D B) F
  have h1 := times_gap r A B C F hx hf hn
  have h2 := times_gap r C D B F hx hf hn
  have h3 := times_gap r B A C F hx hf hn
  have h4 := times_gap r D C B F hx hf hn
  rw [dr_comm r B A] at h3
  rw [dr_comm r D C] at h4
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

theorem dr_same : dr r A A = 0 :=
  le_antisymm (dr_le _ _ _ (fun _ _ _ _ _ _ _ _ _ => by simp)) (dr_nn _ _ _)

inductive Context where
  | hole
  | sumL (c : Context) (A : Chan)
  | sumR (A : Chan) (c : Context)
  | prodL (c : Context) (A : Chan)
  | prodR (A : Chan) (c : Context)

def Context.fill : Context → Chan → Chan
  | .hole,A => A
  | .sumL c B,A => plus (c.fill A) B
  | .sumR B c,A => plus B (c.fill A)
  | .prodL c B,A => times (c.fill A) B
  | .prodR B c,A => times B (c.fill A)

theorem dr_context (c : Context) : dr r (c.fill A) (c.fill B) ≤ dr r A B := by
  induction c with
  | hole => exact le_rfl
  | sumL c C ih =>
    apply (dr_plus _ _ _ _ _).trans
    rw [dr_same]
    exact max_le ih (dr_nn _ _ _)
  | sumR C c ih =>
    apply (dr_plus _ _ _ _ _).trans
    rw [dr_same]
    exact max_le (dr_nn _ _ _) ih
  | prodL c C ih =>
    apply (dr_times _ _ _ _ _).trans
    rw [dr_same,add_zero]
    exact ih
  | prodR C c ih =>
    apply (dr_times _ _ _ _ _).trans
    rw [dr_same,zero_add]
    exact ih

end Info.Scale
