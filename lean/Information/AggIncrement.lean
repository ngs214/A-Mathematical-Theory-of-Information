import Information.AggExpansion
noncomputable section
open Finset
open scoped Classical
namespace Info.Obs
open Bayes

variable {X : Type} [Fintype X] {F : Exp X → ℝ}
variable {q : ℝ} {hq : q ∈ Set.Icc (0:ℝ) 1}
variable {R T : Form X} {s : ℝ} {a : Col X}

theorem Valid.L' (u : Valid R) (hs : 0 ≤ s) : Valid (L R s) :=
  valid_unit.add (u.smul hs)

theorem exchange (u : Valid R) (v : Valid T) (ha : NN a) (e : cut R ha = cut T ha)
    (hs : 0 ≤ s) : op (L (R + ray a) s) (L T s) = op (L R s) (L (T + ray a) s) := by
  have eu : ∀ A : Form X, L (A + ray a) s = L A s + s • ray a := by
    intro A
    rw [L,L,smul_add,add_assoc]
  rw [op_comm ((u.add (valid_ray ha)).L' hs) (v.L' hs),eu,eu,op_add (v.L' hs),
    op_add (u.L' hs),op_comm (v.L' hs) (u.L' hs),op_smul (u.L' hs),op_smul (v.L' hs),
    op_cut (u.L' hs) ha,op_cut (v.L' hs) ha]
  simp only [L,cut_add,cut_smul,e]

variable [Nonempty X]

theorem Local.exchange_delta (d : Local F q hq) (h : Score F) (h₀ : 0 < q) (h₁ : q < 1)
    (u : Valid R) (v : Valid T) (ha : NN a) (e : cut R ha = cut T ha) :
    H F (R + ray a) - H F R = H F (T + ray a) - H F T := by
  have eh {A : Form X} (w : Valid A) := d.expansion h h₀ h₁ w
  have k := valid_ray ha
  have hl := (eh (u.add k)).mul (eh v)
  have hr := (eh u).mul (eh (v.add k))
  have hh : ∀ s : ℝ, 0 ≤ s → H F (L (R + ray a) s) * H F (L T s) =
      H F (L R s) * H F (L (T + ray a) s) := by
    intro s hs
    rw [← h.H_op ((u.add k).L' hs) (v.L' hs),← h.H_op (u.L' hs) ((v.add k).L' hs),
      exchange u v ha e hs]
  have hr' := hr.congr (f₁ := fun s => H F (L (R + ray a) s) * H F (L T s))
    (fun _ hs => hh _ (le_of_lt hs)) (hh 0 le_rfl)
  have k' := (hl.derivWithin (uniqueDiffWithinAt_Ioi _)).symm.trans
    (hr'.derivWithin (uniqueDiffWithinAt_Ioi _))
  simp only [L,zero_smul,add_zero,h.H_unit,one_mul,mul_one] at k'
  linarith

theorem Local.increment (d : Local F q hq) (h : Score F) (h₀ : 0 < q) (h₁ : q < 1)
    (u : Valid R) (ha : NN a) : H F (R + ray a) = H F R + H F (ray a) := by
  have v := u.cut ha.inv
  have e : cut R ha = cut (cut (cut R ha.inv) ha) ha := by
    rw [cut_cut,cut_cut]
    have k : a * (a * a⁻¹) = a := by
      funext i
      simp only [Pi.mul_apply,Pi.inv_apply]
      by_cases hi : a i = 0
      · simp [hi]
      rw [mul_inv_cancel₀ hi,mul_one]
    exact (show ∀ (b : Col X) (hb : NN b), b = a → cut R ha = cut R hb from
      fun b hb eq => by subst b; rfl) _ _ ((mul_assoc _ _ _).trans k)
  have hh := d.exchange_delta h h₀ h₁ u (v.cut ha) ha e
  have hk : cut (cut R ha.inv) ha + ray a = cut (cut R ha.inv + ray 1) ha := by
    rw [cut_add,cut_ray,mul_one]
  rw [hk,h.H_cut (v.add valid_unit) ha,d.unit_increment h h₀ h₁ v,h.H_cut v ha] at hh
  linarith

theorem Local.sum (d : Local F q hq) (h : Score F) (h₀ : 0 < q) (h₁ : q < 1)
    {Y : Type} (s : Finset Y) (a : Y → Col X) (ha : ∀ i, NN (a i)) :
    Valid (∑ i ∈ s, ray (a i)) ∧ H F (∑ i ∈ s, ray (a i)) = ∑ i ∈ s, H F (ray (a i)) := by
  induction s using Finset.induction_on with
  | empty => simp [valid_zero,h.H_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,add_comm (ray _),add_comm (H _ _),
      d.increment h h₀ h₁ ih.1 (ha i),ih.2]
    exact ⟨ih.1.add (valid_ray (ha i)),rfl⟩

theorem Local.columns (d : Local F q hq) (h : Score F) (h₀ : 0 < q) (h₁ : q < 1)
    (P : Exp X) : F P = ∑ y, H F (ray (col P y)) := by
  have k := (d.sum h h₀ h₁ univ (col P) (col_nn P)).2
  have e : ∑ y, ray (col P y) = sig P := by
    funext f
    rw [Finset.sum_apply]
    rfl
  rwa [e,h.H_sig] at k

end Info.Obs
