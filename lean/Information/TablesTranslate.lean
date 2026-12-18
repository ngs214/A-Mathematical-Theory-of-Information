import Information.TablesAnswers
noncomputable section
open Finset Real
open scoped Classical
namespace Info.Tables.RegularFaces
variable {X Z : Type} {S : Z → Set X} {d : ℕ} (H : RegularFaces S d)

def shift {D : Set X} (s t u : H.Answer D) : H.Answer D :=
  ⟨fun x => u.val x - s.val x + t.val x,fun x hx => by
    simp only [s.property.1 x hx,t.property.1 x hx,u.property.1 x hx,sub_zero,add_zero],
    fun F hf hk => by
      simp only [Prod.fst_add,Prod.fst_sub,sum_add_distrib,sum_sub_distrib,
        s.property.2 F hf hk,t.property.2 F hf hk,u.property.2 F hf hk,sub_self,zero_add]⟩

def translate {D : Set X} (s t : H.Answer D) : Equiv.Perm (H.Answer D) where
  toFun := H.shift s t
  invFun := H.shift t s
  left_inv u := by ext x <;> simp [shift,sub_eq_zero]
  right_inv u := by ext x <;> simp [shift,sub_eq_zero]

def flat (A : Type) [Fintype A] (ha : Nonempty A) : Law A :=
  ⟨fun _ => 1 / Fintype.card A,fun _ => by positivity,by
    have e : 0 < Fintype.card A := Fintype.card_pos
    simp [mul_div_cancel₀ _ (show (Fintype.card A:ℝ) ≠ 0 by positivity)]⟩

variable [Fintype X] [NeZero d]

def uniform (i : Z) := flat _ (H.inhabited i)

theorem uniform_map {i : Z} {A : Type} [Fintype A] (f : H.Answer (S i) → A)
    (ho : Function.Surjective f)
    (he : ∀ s t u, f (H.shift s t u) = f t ↔ f u = f s) (a : A) :
    ((H.uniform i).map f).p a = 1 / Fintype.card A := by
  obtain ⟨s,hs⟩ := ho a
  have eq (b : A) : ((H.uniform i).map f).p b = ((H.uniform i).map f).p a := by
    obtain ⟨t,ht⟩ := ho b
    rw [← ht,← hs]
    simp only [Law.map,uniform,flat]
    rw [← Equiv.sum_comp (H.translate s t) (fun u => if f u = f t then
      (1:ℝ) / Fintype.card (H.Answer (S i)) else 0)]
    exact sum_congr rfl fun u _ => if_congr (he s t u) rfl rfl
  have h := ((H.uniform i).map f).total
  have hk : (∑ b : A, ((H.uniform i).map f).p b) =
      ∑ _ : A, ((H.uniform i).map f).p a := sum_congr rfl (fun b _ => eq b)
  rw [hk,sum_const,card_univ,nsmul_eq_mul,mul_comm] at h
  haveI : Nonempty A := ⟨a⟩
  rw [eq_div_iff (by positivity)]
  exact h

theorem uniform_coord {i : Z} {x : X} (hx : x ∈ S i) (u : Letter d) :
    ((H.uniform i).map (fun t => t.val x)).p u = 1 / Fintype.card (Letter d) :=
  H.uniform_map _ (H.coord_onto hx) (fun s t v => by simp [shift,sub_eq_zero]) _

theorem uniform_overlap {i : Z} {D : Set X} (h : D ⊆ S i) (u : H.Answer D) :
    ((H.uniform i).map (H.report h)).p u = 1 / Fintype.card (H.Answer D) := by
  apply H.uniform_map _ (H.onto h)
  intro s t v
  have e (w u : H.Answer (S i)) :
      H.report h w = H.report h u ↔ ∀ x ∈ D, w.val x = u.val x := by
    constructor
    · intro k x hx
      simpa [report,hx] using congrArg (fun y : H.Answer D => y.val x) k
    intro k
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ D
    · simp [report,hx,k x hx]
    simp [report,hx]
  rw [e,e]
  simp [shift,sub_eq_zero]

end Info.Tables.RegularFaces
