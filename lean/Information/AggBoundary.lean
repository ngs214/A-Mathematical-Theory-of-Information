import Information.Profiles
import Information.RankOverlap
import Information.Agg

noncomputable section
open Finset Real
open scoped Classical
namespace Info.Obs
open Bayes

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def pos (t : Law X) := {x | 0 < t.p x}

def gated (t : Law X) (S : Set X) (a : X → ℝ) :=
  if ∀ i ∈ S, 0 < a i then ∏ i, (a i) ^ (t.p i) else 0

def transform (t : Law X) (S : Set X) (P : Channel X Y) :=
  ∑ y, gated t S (fun i => (P i).p y)

def formula (t : Law X) (S : Set X) (P : Exp X) := transform t S P.W

structure Param (X : Type) [Fintype X] where
  t : Law X
  states : Set X
  contains : pos t ⊆ states
  two : states.Nontrivial

def represents (F : Exp X → ℝ) (p : Param X) := F = formula p.t p.states

theorem on_support (t : Law X) (P : Channel X Y) :
    transform t (pos t) P = Rank.hell P t.p := by
  apply sum_congr rfl
  intro y _
  unfold gated
  split
  · rfl
  · next h =>
    push_neg at h
    obtain ⟨i,hi,h₀⟩ := h
    symm
    apply prod_eq_zero (mem_univ i)
    rw [le_antisymm h₀ ((P i).nonneg _)]
    exact zero_rpow (show 0 < t.p i from hi).ne'

def probe (x : X) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) : Exp X :=
  ⟨Bool,fun i =>
    ⟨fun b => if b then (if i = x then 1-s else 0) else (if i = x then s else 1),
      fun b => by dsimp; split_ifs <;> linarith,
      by simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false]; split <;> ring⟩⟩

theorem probe_formula (t : Law X) (S : Set X) (x : X) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : ∃ j ∈ S, j ≠ x) :
    formula t S (probe x s hs hs') = if 0 < s ∨ x ∉ S then s ^ t.p x else 0 := by
  obtain ⟨j,hj,ne⟩ := h
  unfold formula transform probe
  rw [Fintype.sum_bool]
  simp only [gated,if_true,Bool.false_eq_true,if_false]
  have ht : ¬ ∀ i ∈ S, 0 < if i = x then 1-s else 0 := by
    intro e
    simpa [ne] using e j hj
  have hf : (∀ i ∈ S, (0:ℝ) < if i = x then s else 1) ↔ 0 < s ∨ x ∉ S := by
    constructor
    · intro k
      by_cases hx : x ∈ S
      · exact Or.inl (by simpa using k x hx)
      exact Or.inr hx
    · intro k i hi
      split
      · next eq => exact k.resolve_right (fun hn => hn (eq ▸ hi))
      · norm_num
  rw [if_neg ht,zero_add,if_congr hf _ rfl]
  rw [prod_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

theorem probe_half (p : Param X) (x : X) :
    formula p.t p.states (probe x (1/2) (by norm_num) (by norm_num)) = (2:ℝ)^(-p.t.p x) := by
  rw [probe_formula _ _ _ _ _ (p.two.exists_ne x),if_pos (Or.inl (by norm_num))]
  rw [one_div,inv_rpow (by norm_num : (0:ℝ) ≤ 2),rpow_neg (by norm_num : (0:ℝ) ≤ 2)]

theorem probe_zero (t : Law X) {S : Set X} (hs : pos t ⊆ S) (x : X)
    (h : ∃ j ∈ S, j ≠ x) :
    formula t S (probe x 0 le_rfl zero_le_one) = if x ∈ S then 0 else 1 := by
  rw [probe_formula _ _ _ _ _ h]
  by_cases hx : x ∈ S
  · simp [hx]
  · have hz := le_antisymm (le_of_not_gt (fun e => hx (hs (show x ∈ pos t from e)))) (t.nonneg x)
    simp [hz,hx]

theorem probe_recover {F : Exp X → ℝ} {p : Param X} (h : represents F p) (x : X) :
    p.t.p x = -logb 2 (F (probe x (1/2) (by norm_num) (by norm_num))) := by
  rw [show F = _ from h,probe_half,logb_rpow (by norm_num) (by norm_num),neg_neg]

theorem param_unique {F : Exp X → ℝ} {p q : Param X} (h : represents F p)
    (k : represents F q) : p = q := by
  have he : p.t.p = q.t.p := funext fun x => (probe_recover h x).trans (probe_recover k x).symm
  have hs : p.states = q.states := by
    ext x
    have hp := probe_zero p.t p.contains x (p.two.exists_ne x)
    have hq := probe_zero q.t q.contains x (q.two.exists_ne x)
    rw [← show F = _ from h] at hp
    rw [← show F = _ from k] at hq
    rw [hp] at hq
    split_ifs at hq <;> simp_all
  cases p; cases q
  congr
  rename_i a _ _ _ b _ _ _
  cases a; cases b; simp_all

theorem supp_other (t : Law X) (x : X) (h : t.p x = 0) :
    ∃ i ∈ pos t, i ≠ x := by
  by_contra! he
  have hz : ∀ i, t.p i = 0 := by
    intro i
    rcases (t.nonneg i).eq_or_lt with hi|hi
    · exact hi.symm
    · rw [he i hi,h]
  have k := t.total
  simp [hz] at k

theorem finite_boundary {F : Exp X → ℝ} {p : Param X} (h : represents F p) :
    (∀ P, F P = Rank.hell P.W p.t.p) ↔
    ∀ x, F (probe x (1/2) (by norm_num) (by norm_num)) = 1 →
      F (probe x 0 le_rfl zero_le_one) = 1 := by
  constructor
  · intro k x hx
    rw [show F = _ from h,probe_half] at hx
    have ht : p.t.p x = 0 := by
      have e := congrArg (logb 2) hx
      rw [logb_rpow (by norm_num) (by norm_num),logb_one] at e
      exact neg_eq_zero.mp e
    rw [k,← on_support]
    exact (probe_zero p.t (Set.Subset.refl _) x (supp_other p.t x ht)).trans
      (if_neg (show x ∉ pos p.t from by simp [pos,ht]))
  · intro k P
    have he : p.states = pos p.t := by
      apply Set.Subset.antisymm _ p.contains
      intro i hi
      by_contra hn
      have ht := le_antisymm (le_of_not_gt hn) (p.t.nonneg i)
      have e := k i (by rw [show F = _ from h,probe_half,ht,neg_zero,rpow_zero])
      rw [show F = _ from h,probe_zero _ p.contains i (p.two.exists_ne i),if_pos hi] at e
      exact zero_ne_one e
    rw [show F = _ from h,he]
    exact on_support _ _

end Info.Obs
