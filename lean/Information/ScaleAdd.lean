import Information.ScaleRange

noncomputable section
open Finset Sum
open scoped Classical
namespace Info.Scale
variable {X Y Z S R : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S] [Fintype R]

def plus (A B : Chan) : Chan where
  X := A.X ⊕ B.X
  Y := A.Y ⊕ B.Y
  W := Sum.elim (fun i => (A.W i).map inl) (fun j => (B.W j).map inr)

@[simp] theorem ll (A B : Chan) (i : A.X) (y : A.Y) :
    ((plus A B).W (inl i)).p (inl y) = (A.W i).p y := by simp [plus, Law.map]
@[simp] theorem lr (A B : Chan) (i : A.X) (y : B.Y) :
    ((plus A B).W (inl i)).p (inr y) = 0 := by simp [plus, Law.map]
@[simp] theorem rl (A B : Chan) (i : B.X) (y : A.Y) :
    ((plus A B).W (inr i)).p (inl y) = 0 := by simp [plus, Law.map]
@[simp] theorem rr (A B : Chan) (i : B.X) (y : B.Y) :
    ((plus A B).W (inr i)).p (inr y) = (B.W i).p y := by simp [plus, Law.map]

theorem a_plus (A B : Chan) : (a (plus A B)).val = (a A).val + (a B).val := by
  let s : Finset (A.X ⊕ B.X) := best (plus A B)
  have hs := best_sep (plus A B)
  have sl : Sep A s.toLeft := by
    intro i hi j hj y hy hz
    exact inl.inj (hs (inl i) (mem_toLeft.mp hi) (inl j) (mem_toLeft.mp hj)
      (inl y) (by simpa using hy) (by simpa using hz))
  have sr : Sep B s.toRight := by
    intro i hi j hj y hy hz
    exact inr.inj (hs (inr i) (mem_toRight.mp hi) (inr j) (mem_toRight.mp hj)
      (inr y) (by simpa using hy) (by simpa using hz))
  have su : Sep (plus A B) ((best A).disjSum (best B)) := by
    intro i hi j hj y hy hz
    change A.X ⊕ B.X at i j
    change A.Y ⊕ B.Y at y
    cases i <;> cases j <;> cases y <;> simp_all only
      [ll,lr,rl,rr,inl_mem_disjSum,inr_mem_disjSum,lt_self_iff_false, inl.injEq, inr.injEq]
    · apply congrArg inl
      exact best_sep A _ (inl_mem_disjSum.mp hi) _ (inl_mem_disjSum.mp hj) _ hy hz
    · apply congrArg inr
      exact best_sep B _ (inr_mem_disjSum.mp hi) _ (inr_mem_disjSum.mp hj) _ hy hz
  apply le_antisymm
  · change s.card ≤ _
    rw [← card_toLeft_add_card_toRight]
    exact Nat.add_le_add (best_ge sl) (best_ge sr)
  · have h := best_ge su
    rw [card_disjSum] at h
    exact h

omit [Fintype Y] [Fintype Z] in
theorem rank_sum (f : X → Y) (g : S → Z) :
    rank (Sum.map f g) = rank f + rank g := by
  letI : DecidableEq (Y ⊕ Z) := Classical.typeDecidableEq _
  have h : univ.image (Sum.map f g) = (univ.image f).disjSum (univ.image g) := by
    ext z
    cases z <;> simp [Sum.exists]
  simp only [rank, h, card_disjSum, Nat.cast_add]

theorem avg_add (p : Law R) (f g : R → ℝ) :
    avg p (fun i => f i + g i) = avg p f + avg p g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem r_plus_le (A B : Chan) : r (plus A B) ≤ r A + r B := by
  let f (u : (A.X → A.Y) × (B.X → B.Y)) := Sum.map u.1 u.2
  have h : Realizes (plus A B).W ((opt A).prod (opt B)) f := by
    apply realizes_test.mpr
    intro x w
    rw [avg_prod]
    change A.X ⊕ B.X at x
    cases x with
    | inl i =>
      simp only [f, Sum.map_inl, avg_const]
      exact (push_avg (A.W i) inl w).trans
        (realizes_test.mp (opt_realizes A) i (w ∘ inl))
    | inr i =>
      simp only [f, Sum.map_inr, avg_const]
      exact (push_avg (B.W i) inr w).trans
        (realizes_test.mp (opt_realizes B) i (w ∘ inr))
  apply (r_le h).trans
  rw [avg_prod]
  have hh : (fun (i : A.X → A.Y) => avg (opt B) fun j => rank (f (i,j))) =
      fun i => rank i + r B := by
    funext i
    have ht : (fun j => rank (f (i,j))) = fun j => rank i + rank j :=
      funext (rank_sum i)
    rw [ht, avg_add, avg_const]
    rfl
  rw [hh, avg_add, avg_const]
  exact le_rfl

theorem r_plus_ge (A B : Chan) : r A + r B ≤ r (plus A B) := by
  let p := opt (plus A B)
  let L : A.Y ⊕ B.Y → A.Y := Sum.elim id (fun _ => Classical.choice A.ny)
  let R' : A.Y ⊕ B.Y → B.Y := Sum.elim (fun _ => Classical.choice B.ny) id
  let F := fun (u : (A.X ⊕ B.X → A.Y ⊕ B.Y)) => L ∘ u ∘ inl
  let G := fun (u : (A.X ⊕ B.X → A.Y ⊕ B.Y)) => R' ∘ u ∘ inr
  have hl : Realizes A.W p F := by
    apply realizes_test.mpr
    intro i w
    exact (push_avg (A.W i) inl (w ∘ L)).symm.trans
      (realizes_test.mp (opt_realizes (plus A B)) (inl i) (w ∘ L))
  have hr : Realizes B.W p G := by
    apply realizes_test.mpr
    intro i w
    exact (push_avg (B.W i) inr (w ∘ R')).symm.trans
      (realizes_test.mp (opt_realizes (plus A B)) (inr i) (w ∘ R'))
  apply (add_le_add (r_le hl) (r_le hr)).trans
  rw [← avg_add]
  apply avg_mono p
  intro f hf
  have hp := support (opt_realizes (plus A B)) hf
  change (A.X ⊕ B.X → A.Y ⊕ B.Y) at f
  have he : Sum.map (F f) (G f) = f := by
    funext x
    have hx := hp x
    simp only [id] at hx
    change A.X ⊕ B.X at x
    cases x with
    | inl i =>
      simp only [Sum.map_inl, F, Function.comp_apply]
      cases h : f (inl i) with
      | inl y => rfl
      | inr y => simp [h] at hx
    | inr i =>
      simp only [Sum.map_inr, G, Function.comp_apply]
      cases h : f (inr i) with
      | inr y => rfl
      | inl y => simp [h] at hx
  exact le_of_eq ((rank_sum _ _).symm.trans (congrArg rank he))

theorem r_plus (A B : Chan) : r (plus A B) = r A + r B :=
  le_antisymm (r_plus_le A B) (r_plus_ge A B)

def Additive (f : Chan → ℝ) : Prop := ∀ A B, f (plus A B) = f A + f B
def M (f : Chan → ℝ) := references.Cal f ∧ Additive f
theorem low_M : M references.low :=
  ⟨references.low_cal, fun A B => by rw [low_eq, low_eq, low_eq, a_plus, Nat.cast_add]⟩
theorem r_M : M r := ⟨⟨r_mono, r_ref⟩, r_plus⟩

theorem blend_M {f g : Chan → ℝ} {q : ℝ}
    (hf : M f) (hg : M g) (hq : q ∈ Set.Icc (0:ℝ) 1) : M (blend f g q) := by
  refine ⟨references.blend_cal hf.1 hg.1 hq, fun A B => ?_⟩
  simp only [blend, hf.2 A B, hg.2 A B]
  ring

end Info.Scale
