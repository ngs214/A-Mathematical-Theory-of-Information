import Information.RankContinuous
import Information.AggKL

/-! Share optimization, including unnormalized weights, absent shares,
    signed orders, and equality for the unique optimum. -/
noncomputable section
namespace Info.Rank.Allocation
open Finset Real Filter Info.Agg
open scoped Classical Topology
variable {I : Type} [Fintype I] {p : ℝ}

structure Weights (I : Type) [Fintype I] where
  a : I → ℝ
  nn : ∀ i, 0 ≤ a i
  live : ∃ i, 0 < a i

variable (w : Weights I)

def valid (p : ℝ) := p ≠ 0 ∧ (p < 0 → ∀ i, 0 < w.a i)

def S (p : ℝ) := ∑ i, w.a i ^ p
def normP (p : ℝ) := S w p ^ (1/p)

lemma S_pos (p : ℝ) : 0 < S w p := by
  obtain ⟨i,hi⟩ := w.live
  exact sum_pos' (fun j _ => rpow_nonneg (w.nn j) _) ⟨i,mem_univ _,rpow_pos_of_pos hi _⟩

lemma norm_pos (p : ℝ) : 0 < normP w p := rpow_pos_of_pos (S_pos w _) _

def star (p : ℝ) : Info.Law I where
  p i := w.a i ^ p / S w p
  nonneg i := div_nonneg (rpow_nonneg (w.nn i) p) (S_pos w _).le
  total := by rw [← sum_div]; exact div_self (S_pos w _).ne'

lemma live_star (hp : p ≠ 0) (i : I) : 0 < (star w p).p i ↔ 0 < w.a i := by
  refine ⟨fun h => (w.nn i).lt_of_ne fun he => ?_,fun h =>
    div_pos (rpow_pos_of_pos h _) (S_pos w _)⟩
  simp [star,← he,zero_rpow hp] at h

lemma recover (hp : p ≠ 0) (i : I) :
    normP w p * (star w p).p i ^ (1/p) = w.a i := by
  rw [normP,star,div_rpow (rpow_nonneg (w.nn i) _) (S_pos w _).le,one_div,
    rpow_rpow_inv (w.nn i) hp,mul_div_cancel₀ _ (rpow_pos_of_pos (S_pos w _) _).ne']

def weighted (p : ℝ) (q : Info.Law I) := ∑ i, w.a i * q.p i ^ (1-1/p)
def missing (q : Info.Law I) := ∃ i, 0 < w.a i ∧ q.p i = 0
def price (p : ℝ) (q : Info.Law I) : EReal :=
  if 0 < p ∧ p < 1 ∧ missing w q then ⊤ else (weighted w p q : ℝ)

lemma scaled (hp : p ≠ 0) (q : Info.Law I) :
    weighted w p q = normP w p * zFinite (star w p) q (1/p) := by
  simp only [weighted,zFinite,mul_sum,← mul_assoc,recover w hp]

lemma one_ratio (p : ℝ) : 1 < 1/p ↔ 0 < p ∧ p < 1 := by
  rcases lt_or_ge 0 p with h|h
  · rw [lt_div_iff₀ h,one_mul,and_iff_right h]
  · simp only [not_lt_of_ge h,false_and,not_lt_of_ge
      ((div_nonpos_of_nonneg_of_nonpos one_pos.le h).trans one_pos.le)]

theorem guess_shares (hp : valid w p) (q : Info.Law I) :
    price w p q = (normP w p : EReal) * zExt (star w p) q (1/p) := by
  have hs : singular (star w p) q ↔ missing w q := by
    simp only [singular,missing,live_star w hp.1]
  have hz : ¬(1/p < 0 ∧ singular q (star w p)) := by
    rintro ⟨hr,i,_,hi⟩
    have h : p < 0 := lt_of_not_ge (fun e => hr.not_le (div_nonneg one_pos.le e))
    exact ((live_star w hp.1 i).mpr (hp.2 h i)).ne' hi
  simp only [price,zExt,or_iff_left hz,one_ratio,hs,and_assoc]
  split
  · exact (EReal.coe_mul_top_of_pos (norm_pos w p)).symm
  · rw [scaled w hp.1,EReal.coe_mul]

theorem optimum (hp : valid w p) : price w p (star w p) = (normP w p : EReal) := by
  rw [guess_shares w hp,same,mul_one]

theorem minimum (hp : valid w p) (hr : p < 1) (q : Info.Law I) (hne : q ≠ star w p) :
    (normP w p : EReal) < price w p q := by
  have h : 1 < zExt (star w p) q (1/p) := by
    rcases lt_or_gt_of_ne hp.1 with e|e
    · rw [z_swap]
      exact exterior (by linarith [div_neg_of_pos_of_neg one_pos e]) hne
    exact exterior ((one_ratio p).mpr ⟨e,hr⟩) hne.symm
  rw [guess_shares w hp]
  generalize zExt (star w p) q (1/p) = z at *
  induction z
  · exact False.elim (not_lt_of_ge bot_le h)
  · rw [← EReal.coe_mul,EReal.coe_lt_coe_iff]
    rw [← EReal.coe_one,EReal.coe_lt_coe_iff] at h
    exact lt_mul_of_one_lt_right (norm_pos w _) h
  · rw [EReal.coe_mul_top_of_pos (norm_pos w _)]
    exact EReal.coe_lt_top _

theorem maximum (hp : 1 < p) (q : Info.Law I) (hne : q ≠ star w p) :
    price w p q < (normP w p : EReal) := by
  have h0 := zero_lt_one.trans hp
  have h : zExt (star w p) q (1/p) < 1 :=
    interior (div_pos one_pos h0) ((div_lt_one h0).mpr hp) hne.symm
  rw [guess_shares w ⟨h0.ne',fun e => (e.asymm h0).elim⟩]
  rw [zExt] at h ⊢
  split at h
  next hh => exact False.elim (not_lt_of_ge le_top h)
  next hh =>
    rw [if_neg hh,← EReal.coe_mul,EReal.coe_lt_coe_iff]
    rw [← EReal.coe_one,EReal.coe_lt_coe_iff] at h
    exact mul_lt_of_lt_one_right (norm_pos w _) h

theorem constant_one (q : Info.Law I) : weighted w 1 q = normP w 1 := by
  simp [weighted,normP,S]

def loss (q : Info.Law I) : EReal :=
  if missing w q then ⊤ else
    ((∑ i, w.a i * logb 2 ((star w 1).p i / q.p i)) : ℝ)

theorem log_loss (q : Info.Law I) :
    loss w q = (normP w 1 : EReal) * D1 (star w 1) q ∧
    0 ≤ loss w q ∧ (loss w q = 0 ↔ q = star w 1) := by
  have hs : singular (star w 1) q ↔ missing w q := by
    simp only [singular,missing,live_star w one_ne_zero]
  have he : loss w q = (normP w 1 : EReal) * D1 (star w 1) q := by
    simp only [loss,D1,hs]
    split
    · exact (EReal.coe_mul_top_of_pos (norm_pos w 1)).symm
    · rw [← EReal.coe_mul,rel,mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_assoc]
      have hw := recover w one_ne_zero i
      simp only [div_one,rpow_one] at hw
      rw [hw]
  refine ⟨he,?_⟩
  by_cases h : q = star w 1
  · rw [he,h,KL_same,mul_zero]
    simp
  have hp := KL_positive (Ne.symm h)
  have hz : 0 < loss w q := by
    rw [he,D1]
    split
    · rw [EReal.coe_mul_top_of_pos (norm_pos w 1)]
      exact EReal.coe_lt_top 0
    next h' =>
      rw [D1,if_neg h',EReal.coe_pos] at hp
      rw [← EReal.coe_mul,EReal.coe_pos]
      exact mul_pos (norm_pos w 1) hp
  exact ⟨hz.le,iff_of_false hz.ne' h⟩

theorem absent (q : Info.Law I) (h : missing w q) (hp : 0 < p) (hp' : p < 1) :
    price w p q = ⊤ ∧ loss w q = ⊤ := by
  simp [price,loss,h,hp,hp']

end Info.Rank.Allocation
