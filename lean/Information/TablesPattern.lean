import Information.TablesAlternate
import Mathlib.Data.ZMod.Basic
noncomputable section
open scoped Classical
namespace Info.Tables

abbrev Digits (X : Type) (d : ℕ) := X → ZMod d
abbrev Form (X Z : Type) (d : ℕ) := Z → Digits X d → X → ZMod d

def Fits {X Z : Type} {d : ℕ} (S : Z → Set X) (w : Form X Z d)
    (A : Set X) (g : Digits X d) : Prop :=
  (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ∈ A → y ∈ A) ∧
    ∀ i, ∃ (t : Digits X d) (b : ZMod d), ∀ x ∈ S i, x ∈ A → g x = b + w i t x

structure Obstruction {X Z : Type} (S : Z → Set X) (d : ℕ) where
  word : Form X Z d
  uniform : ∀ i x, ∃ e : Equiv.Perm (Digits X d), ∀ t, word i t x = (e t) x
  localTest : ∀ i j, ∃ e : Equiv.Perm (Digits X d), ∀ t, ∀ x ∈ S i ∩ S j, word i t x = word j (e t) x
  blocked : ∃ a, ∀ A, a ∈ A → ∀ g, ¬ Fits S word A g

variable {X Z : Type} {S : Z → Set X} {C : Set X} {u v : X} {d : ℕ}

def changeAt (x : X) (b : ZMod d) : Equiv.Perm (Digits X d) where
  toFun t y := if y = x then t y + b else t y
  invFun t y := if y = x then t y - b else t y
  left_inv t := by funext y; by_cases h : y = x <;> simp [h]
  right_inv t := by funext y; by_cases h : y = x <;> simp [h]

def twist (S : Z → Set X) (u v : X) (i : Z) (x : X) : ZMod 2 :=
  if u ∈ S i ∧ x = v then 1 else 0

def cycleWord (S : Z → Set X) (C : Set X) (u v : X) : Form X Z 2 :=
  fun i t x => if x ∈ C then t u + twist S u v i x else t x

def cycleObstruction (h : alternate S C u v) : Obstruction S 2 where
  word := cycleWord S C u v
  uniform := by
    intro i x
    by_cases hx : x ∈ C
    · let e : Equiv.Perm (Digits X 2) :=
        Equiv.arrowCongr (Equiv.swap u x) (Equiv.refl (ZMod 2))
      refine ⟨e.trans (changeAt x (twist S u v i x)),fun t => ?_⟩
      simp [e,Equiv.arrowCongr,cycleWord,changeAt,hx]
    · exact ⟨Equiv.refl _,fun t => by simp [cycleWord,hx]⟩
  localTest := by
    intro i j
    let b : ZMod 2 := if v ∈ S i ∩ S j then twist S u v i v - twist S u v j v else 0
    refine ⟨changeAt u b,fun t x hx => ?_⟩
    have hu := h.1
    by_cases hc : x ∈ C
    · have k : twist S u v i x = b + twist S u v j x := by
        by_cases e : x = v
        · subst x; simp [b,hx]
        · have k' : b = 0 := by
            unfold b
            split
            · next hV =>
              have he : u ∈ S i ↔ u ∈ S j := by
                constructor
                · intro hi
                  have hh := (h.2.2.2.2.1 i hi hV.1 x hc hx.1).resolve_right e
                  exact hh ▸ hx.2
                · intro hj
                  have hh := (h.2.2.2.2.1 j hj hV.2 x hc hx.2).resolve_right e
                  exact hh ▸ hx.1
              simp [twist,he]
            · rfl
          simp [twist,e,k']
      simp only [cycleWord,if_pos hc,changeAt,Equiv.coe_fn_mk,if_true]
      rw [k,add_assoc]
    · have ne : x ≠ u := fun e => hc (e.symm ▸ hu)
      simp [cycleWord,hc,changeAt,ne]
  blocked := by
    refine ⟨u,fun A hu g hf => ?_⟩
    have k : ∀ y ∈ C, Route (deleteEdge (touch S) u v) C u y → y ∈ A ∧ g u = g y := by
      intro y hy r
      clear hy
      induction r with
      | start => exact ⟨hu,rfl⟩
      | @step a b prev e hb ih =>
        obtain ⟨i,hi,hj⟩ := e.1
        obtain ⟨t,c,hc⟩ := hf.2 i
        have hab := hf.1 i a hi b hj ih.1
        refine ⟨hab,ih.2.trans ?_⟩
        rw [hc a hi ih.1,hc b hj hab]
        by_cases hv : u ∈ S i ∧ v ∈ S i
        · have ha' := h.2.2.2.2.1 i hv.1 hv.2 a prev.mem hi
          have hb' := h.2.2.2.2.1 i hv.1 hv.2 b hb hj
          have he : a = b := by
            rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl
            · rfl
            · exact (e.2.1 ⟨rfl,rfl⟩).elim
            · exact (e.2.2 ⟨rfl,rfl⟩).elim
            · rfl
          rw [he]
        · have no : ∀ x ∈ S i, twist S u v i x = 0 := by
            intro x hx
            apply if_neg
            rintro ⟨h',rfl⟩
            exact hv ⟨h',hx⟩
          simp [cycleWord,prev.mem,hb,no a hi,no b hj]
    obtain ⟨hv,eq⟩ := k v h.2.1 h.2.2.2.2.2
    obtain ⟨i,hi,hj⟩ := h.2.2.1
    obtain ⟨t,c,hc⟩ := hf.2 i
    rw [hc u hi hu,hc v hj hv] at eq
    simp [cycleWord,h.1,h.2.1,twist,hi,h.2.2.2.1] at eq

end Info.Tables
