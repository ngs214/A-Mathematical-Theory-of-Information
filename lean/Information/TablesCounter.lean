import Information.TablesObstruct
import Mathlib.Tactic.Positivity
noncomputable section
open Finset Real
open scoped Classical
namespace Info.Tables

abbrev Tape (X : Type) (d : ℕ) := Digits X d × (X → Bool)

variable {X Z : Type} [Fintype X] {d : ℕ} [NeZero d] {S : Z → Set X}

def mark (w : Form X Z d) (i : Z) (x : X) (t : Tape X d) : ℕ :=
  (w i t.1 x).val + if t.2 x then d else 0

def plain (a : X) (t : Tape X d) : ℕ :=
  (t.1 a).val + if t.2 a then d else 0

omit [Fintype X] in
theorem mark_mod (w : Form X Z d) (i : Z) (x : X) (t : Tape X d) :
    (mark w i x t : ZMod d) = w i t.1 x := by
  unfold mark
  split <;> simp [ZMod.natCast_zmod_val,ZMod.natCast_self]

omit [Fintype X] [NeZero d] in
theorem mark_eq (h : Obstruction S d) (a : X) (i : Z) (x : X) :
    ∃ e : Equiv.Perm (Tape X d), ∀ t, mark h.word i x t = plain a (e t) := by
  obtain ⟨e,he⟩ := h.uniform i x
  let q := Equiv.swap x a
  let f := e.trans (Equiv.arrowCongr q (Equiv.refl _))
  let g := Equiv.arrowCongr q (Equiv.refl Bool)
  refine ⟨Equiv.prodCongr f g,fun t => ?_⟩
  simp [mark,plain,he,f,g,q,Equiv.arrowCongr]

omit [Fintype X] in
theorem mark_ne (h : Obstruction S d) (i : Z) {x y : X} (ne : x ≠ y) :
    ∃ t, mark h.word i x t ≠ mark h.word i y t := by
  let b := fun z => decide (z = x)
  let t : Tape X d := (fun _ => 0,b)
  refine ⟨t,?_⟩
  have hv := ZMod.val_lt (h.word i t.1 y)
  simp only [mark,t,b,decide_eq_true_eq,if_true,if_neg (Ne.symm ne)]
  dsimp [t] at hv
  omega

def norm (a : X) (d : ℕ) [NeZero d] (r : ℝ) : ℝ := ∑ t : Tape X d, r ^ plain a t

theorem norm_pos (a : X) (d : ℕ) [NeZero d] {r : ℝ} (hr : 0 < r) :
    0 < norm a d r := sum_pos (fun _ _ => by positivity) univ_nonempty

def baseLaw (a : X) (d : ℕ) [NeZero d] {r : ℝ} (hr : 0 < r) : Law (Tape X d) where
  p t := r ^ plain a t / norm a d r
  nonneg t := div_nonneg (pow_nonneg hr.le _) (norm_pos a d hr).le
  total := by rw [← sum_div]; exact div_self (norm_pos a d hr).ne'

def counter (h : Obstruction S d) (a : X) {r : ℝ} (hr : 0 < r) :
    Family X (fun _ : Z => Tape X d) := fun i x =>
  ⟨fun t => r ^ mark h.word i x t / norm a d r, fun t =>
    div_nonneg (pow_nonneg hr.le _) (norm_pos a d hr).le,by
      obtain ⟨e,he⟩ := mark_eq h a i x
      simp_rw [he]
      exact (Equiv.sum_comp e ((baseLaw a d hr).p)).trans (baseLaw a d hr).total⟩

theorem counter_perm (h : Obstruction S d) (a : X) {r : ℝ} (hr : 0 < r) (i : Z) (x : X) :
    ∃ e : Equiv.Perm (Tape X d), ∀ t, (counter h a hr i x).p t = (baseLaw a d hr).p (e t) := by
  obtain ⟨e,he⟩ := mark_eq h a i x
  exact ⟨e,fun t => by simp [counter,baseLaw,he]⟩

theorem counter_distinct (h : Obstruction S d) (a : X) {r : ℝ} (hr : 1 < r) (i : Z) :
    Function.Injective (fun x => (counter h a (one_pos.trans hr) i x).p) := by
  intro x y eq
  by_contra ne
  obtain ⟨t,ht⟩ := mark_ne h i ne
  have eh := congrFun eq t
  simp only [counter,div_left_inj' (norm_pos a d (one_pos.trans hr)).ne'] at eh
  exact ht ((pow_right_strictMono₀ hr).injective eh)

theorem counter_supplies (h : Obstruction S d) (a : X) {r : ℝ} (hr : 0 < r) (i j : Z) :
    Supplies (S i ∩ S j) (counter h a hr i) (counter h a hr j) := by
  obtain ⟨e,he⟩ := h.localTest i j
  let q : Equiv.Perm (Tape X d) := Equiv.prodCongr e (Equiv.refl _)
  have hk : ∀ t, ∀ x ∈ S i ∩ S j, mark h.word i x t = mark h.word j x (q t) :=
    fun t x hx => by simp [mark,q,he t.1 x hx]
  refine ⟨fun t => Law.pure (q t),fun x hx u => ?_⟩
  simp only [Law.pure,mul_ite,mul_one,mul_zero,Equiv.apply_eq_iff_eq_symm_apply,
    sum_ite_eq',mem_univ,if_true]
  simp only [counter,hk (q.symm u) x hx,Equiv.apply_symm_apply]

theorem counter_overlap (h : Obstruction S d) (a : X) {r : ℝ} (hr : 0 < r) (i j : Z) :
    Equivalent (S i ∩ S j) (counter h a hr i) (counter h a hr j) := by
  exact ⟨counter_supplies h a hr i j,by rw [Set.inter_comm]; exact counter_supplies h a hr j i⟩

end Info.Tables
