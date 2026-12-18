import Information.Basic
import Mathlib.Data.Fintype.Powerset

noncomputable section
open Finset
open scoped Classical
namespace Info

variable {M L : ℕ} {I Y R : Type} [Fintype Y] [Fintype R]

/-- A decoder's list is the set of guesses along the all-failures path. -/
def hit (A : Channel I Y) (e : Fin M → I) (d : Y → Finset (Fin M)) (j : Fin M) :=
  (A (e j)).mass (univ.filter fun y => j ∈ d y)

def score (p : Law (Fin M)) (A : Channel I Y) (e : Fin M → I)
    (d : Y → Finset (Fin M)) := ∑ j, p.p j * hit A e d j

def firstMass (p : Law (Fin M)) (n : ℕ) :=
  p.mass (univ.filter fun j => j.val < n)

/-- P1 with a single encoder chosen outside the budget quantifier. -/
def OptimalLists (A : Channel I Y) (p : Law (Fin M)) : Prop :=
  (∀ (L : ℕ) (R : Type) [Fintype R] (w : Law R)
    (e : R → Fin M → I) (d : R → Y → Finset (Fin M)),
    (∀ r y, (d r y).card ≤ L) →
    (∑ r, w.p r * score p A (e r) (d r)) ≤ firstMass p (2 * L)) ∧
  ∃ e : Fin M → I, ∀ L : ℕ, ∃ d : Y → Finset (Fin M),
    (∀ y, (d y).card ≤ L) ∧ score p A e d = firstMass p (2 * L)

theorem top_bound (p : Law (Fin M)) (h : Antitone p.p) (n : ℕ)
    (q : Fin M → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1)
    (hs : ∑ i, q i ≤ n) : ∑ i, p.p i * q i ≤ firstMass p n := by
  unfold firstMass Law.mass
  by_cases hn : n < M
  · let t := p.p ⟨n, hn⟩
    have ht : 0 ≤ t := p.nonneg _
    have hc : (univ.filter (fun i : Fin M => i.val < n)).card = n := by
      have he : (univ.filter (fun i : Fin M => i.val < n)) = Iio (⟨n, hn⟩ : Fin M) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_Iio]
        rfl
      rw [he, Fin.card_Iio]
    have he : (∑ i : Fin M, if i.val < n then t else 0) = n * t := by
      rw [← sum_filter, sum_const, hc, nsmul_eq_mul]
    rw [sum_filter]
    have hi : ∀ i : Fin M, p.p i * q i ≤
        (if i.val < n then p.p i else 0) + q i * t - (if i.val < n then t else 0) := by
      intro i
      split
      · next hlt =>
        have hh : t ≤ p.p i := h (show i ≤ ⟨n, hn⟩ from hlt.le)
        nlinarith [h1 i]
      · next hge =>
        have hh : p.p i ≤ t := h (show (⟨n, hn⟩ : Fin M) ≤ i from Nat.le_of_not_lt hge)
        nlinarith [h0 i]
    apply (sum_le_sum (s := univ) (fun i _ => hi i)).trans
    rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, he]
    linarith [mul_le_mul_of_nonneg_right hs ht]
  · have hall : ∀ i : Fin M, i.val < n := fun i => lt_of_lt_of_le i.isLt (le_of_not_gt hn)
    simp [hall]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (p.nonneg i) (h1 i)

theorem budget (A : Channel I Y) (e : Fin M → I) (d : Y → Finset (Fin M))
    (hd : ∀ y, (d y).card ≤ L) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ i y, (A i).p y ≤ c) :
    (∑ i, hit A e d i) ≤ Fintype.card Y * (L * c) := by
  simp only [hit, Law.mass, sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _y : Y, (L : ℝ) * c := by
      refine sum_le_sum fun y _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      apply (sum_le_sum (fun i _ => hb (e i) y)).trans
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd y) hc
    _ = _ := by simp

/-- Two disjoint codewords plus a column bound suffice. -/
theorem list_principle (A : Channel I Y) (p : Law (Fin M)) (hp : Antitone p.p)
    (enc : Fin 2 → I) (readBit : Y → Fin 2)
    (clean : ∀ b y, readBit y ≠ b → (A (enc b)).p y = 0)
    (c : ℝ) (hc : 0 ≤ c) (hb : ∀ i y, (A i).p y ≤ c)
    (cap : Fintype.card Y * c = 2) : OptimalLists A p := by
  constructor
  · intro L R fR w e d hd
    apply w.avg_le
    intro r
    apply top_bound p hp _ _ _ (fun _ => Law.mass_le _ _)
    · apply (budget A (e r) (d r) (hd r) hc hb).trans
      push_cast
      rw [← cap]
      exact le_of_eq (by ring)
    · intro i
      exact sum_nonneg fun _ _ => Law.nonneg _ _
  · let bit (i : Fin M) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
    refine ⟨enc ∘ bit, fun L => ?_⟩
    let D (y : Y) := univ.filter fun i : Fin M => i.val < 2 * L ∧ bit i = readBit y
    refine ⟨D, fun y => ?_, ?_⟩
    · have inj : Set.InjOn (fun i : Fin M => i.val / 2) (D y) := by
        intro i hi j hj he
        have h := congrArg Fin.val (((mem_filter.mp hi).2.2).trans ((mem_filter.mp hj).2.2).symm)
        change i.val % 2 = j.val % 2 at h
        apply Fin.ext
        dsimp at he
        omega
      have sub : (D y).image (fun i => i.val / 2) ⊆ range L := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        have := (mem_filter.mp hi).2.1
        rw [mem_range]
        omega
      simpa [card_image_of_injOn inj] using card_le_card sub
    · unfold score firstMass Law.mass
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      unfold hit Law.mass
      rw [sum_filter]
      by_cases hi : i.val < 2 * L
      · rw [if_pos hi]
        have hh : ∀ y, (if i ∈ D y then (A ((enc ∘ bit) i)).p y else 0) =
            (A ((enc ∘ bit) i)).p y := by
          intro y
          split
          · rfl
          · next h =>
            exact (clean (bit i) y (fun he => h (mem_filter.mpr ⟨mem_univ _,hi,he.symm⟩))).symm
        simp only [hh, Law.total, mul_one]
      · simp [D, hi]

abbrev Point := Fin 4
abbrev Pair4 := {E : Finset Point // E.card = 2}

def four : Channel Pair4 Point := fun E =>
  { p := fun y => if y ∈ E.val then 1/2 else 0
    nonneg := by intro y; split <;> norm_num
    total := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, E.property]
      norm_num }

def splitPair (b : Fin 2) : Pair4 :=
  if b = 0 then ⟨{0,1}, by decide⟩ else ⟨{2,3}, by decide⟩
def whichHalf (y : Point) : Fin 2 := if y.val < 2 then 0 else 1

theorem four_lists (p : Law (Fin M)) (hp : Antitone p.p) : OptimalLists four p := by
  apply list_principle four p hp splitPair whichHalf _ (1/2) (by norm_num)
  · intro E y
    simp only [four]
    split <;> norm_num
  · norm_num [Point]
  · intro b y h
    have hdis : ∀ b y, whichHalf y ≠ b → y ∉ (splitPair b).val := by decide
    exact if_neg (hdis b y h)

theorem bit_lists (p : Law (Fin M)) (hp : Antitone p.p) : OptimalLists (idChan (Fin 2)) p := by
  apply list_principle _ p hp id id _ 1 (by norm_num)
  · intro i y
    simp only [idChan, Law.pure]
    split <;> norm_num
  · norm_num
  · intro b y h
    exact if_neg (Ne.symm h)

theorem four_point_lists (p : Law (Fin M)) (hp : Antitone p.p) :
    OptimalLists four p ∧ OptimalLists (idChan (Fin 2)) p :=
  ⟨four_lists p hp, bit_lists p hp⟩
end Info
