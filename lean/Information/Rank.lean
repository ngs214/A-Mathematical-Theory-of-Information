import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive support lists, actual ranks, and the shared scheduling inequality.
    References to sections/measurement.tex L3, T3, T4. -/
noncomputable section
namespace Info.Rank
open Finset Filter Real
open scoped Topology

variable {I : Type} [Fintype I] {N : ℕ}

/-- A probability law on its positive support. -/
structure Law (I : Type) [Fintype I] where
  mass : I → ℝ
  pos : ∀ i, 0 < mass i
  total : ∑ i, mass i = 1

instance : CoeFun (Law I) (fun _ => I → ℝ) := ⟨Law.mass⟩

def idx (j : Fin N) : ℝ := j.val + 1
lemma idx_pos (j : Fin N) : 0 < idx j := by unfold idx; positivity

def h (n : ℕ) : ℝ := ↑(harmonic n)
lemma h_eq (n : ℕ) : h n = ∑ j : Fin n, 1 / idx j := by
  simp [h, harmonic, idx, one_div]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ) + 1)⁻¹) n).symm

lemma h_pos (hn : 0 < N) : 0 < h N := by
  letI : NeZero N := ⟨hn.ne'⟩
  rw [h_eq]
  exact sum_pos (fun i _ => one_div_pos.mpr (idx_pos i)) univ_nonempty

lemma h_mono : Monotone h := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [h, harmonic_succ, Rat.cast_add]
  simp
  positivity

lemma h_lim : Tendsto h atTop atTop := by
  have u : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have v := tendsto_harmonic_sub_log.add_atTop u
  simpa [h] using v

lemma h_diff {d : ℕ} (hn : 0 < N) (hd : 0 < d) :
    h (d * N) - h N ≤ log d := by
  have le : N ≤ d * N := Nat.le_mul_of_pos_left N hd
  have p := strictAnti_eulerMascheroniSeq'.antitone le
  simp only [eulerMascheroniSeq', hn.ne', if_false, (Nat.mul_pos hd hn).ne', Nat.cast_mul,
    log_mul (by positivity : (d : ℝ) ≠ 0) (by positivity : (N : ℝ) ≠ 0)] at p
  unfold h
  linarith

/-- Ranks are bijections to 1,...,card I (stored zero-based), with arbitrary ties. -/
structure Sorted (w : I → ℝ) where
  ord : I ≃ Fin (Fintype.card I)
  sorted : ∀ {x y}, ord x ≤ ord y → w y ≤ w x

def sort (w : I → ℝ) : Sorted w := by
  let e := Fintype.equivFin I
  let f := fun k => - w (e.symm k)
  let σ := Tuple.sort f
  refine ⟨e.trans σ.symm, ?_⟩
  intro x y hxy
  have g : σ.symm (e x) ≤ σ.symm (e y) := hxy
  have a : f (σ (σ.symm (e x))) ≤ f (σ (σ.symm (e y))) := Tuple.monotone_sort f g
  simpa [f] using a

variable {w : I → ℝ}

def Sorted.rank (s : Sorted w) (x : I) := idx (s.ord x)
lemma Sorted.pos (s : Sorted w) (x : I) : 0 < s.rank x := idx_pos _

lemma Sorted.count (s : Sorted w) (x : I) :
    s.rank x = ∑ y : I, if s.ord y ≤ s.ord x then (1:ℝ) else 0 := by
  rw [s.ord.sum_comp (fun z => if z ≤ s.ord x then (1:ℝ) else 0)]
  rw [← sum_filter]
  have he : univ.filter (fun z => z ≤ s.ord x) = Iic (s.ord x) := by ext; simp
  simp [he, rank, idx, Fin.card_Iic]

def priority (q : Law I) (N : ℕ) (x : I × Fin N) : ℝ := q x.1 / idx x.2

lemma row_count (f : Fin N → Prop) [DecidablePred f] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ j, f j → (idx j) * a ≤ b) :
    (∑ j, if f j then (1:ℝ) else 0) * a ≤ b := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  by_cases h : (univ.filter f).Nonempty
  · let t := (univ.filter f).max' h
    have le : univ.filter f ⊆ Iic t := fun i hi => mem_Iic.mpr (le_max' _ i hi)
    have le' := card_le_card le
    rw [Fin.card_Iic] at le'
    have le'' : ((univ.filter f).card : ℝ) ≤ idx t := by unfold idx; exact_mod_cast le'
    exact (mul_le_mul_of_nonneg_right le'' ha).trans
      (hf t (mem_filter.mp (max'_mem _ h)).2)
  · simpa [not_nonempty_iff_eq_empty.mp h] using hb

/-- Priority upper bound for *every* resolution of ties, including truncated rows. -/
theorem schedule (q : Law I) (s : Sorted (priority q N)) (x : I × Fin N) :
    s.rank x ≤ idx x.2 / q x.1 := by
  have hq := q.pos x.1
  have hj := idx_pos x.2
  have hP : 0 < priority q N x := div_pos hq hj
  have key : s.rank x * priority q N x ≤ 1 := by
    rw [s.count, Fintype.sum_prod_type, sum_mul]
    refine le_trans ?_ (le_of_eq q.total)
    refine sum_le_sum fun i _ => row_count (fun j => s.ord (i,j) ≤ s.ord x)
      hP.le (q.pos i).le ?_
    intro j hj'
    rw [mul_comm]
    exact (le_div_iff₀ (idx_pos j)).mp (s.sorted hj')
  rw [priority, ← mul_div_assoc, div_le_iff₀ hj, one_mul] at key
  exact (le_div_iff₀ hq).mpr key

lemma Sorted.reciprocal (s : Sorted w) :
    ∑ i, 1 / s.rank i = h (Fintype.card I) := by
  rw [h_eq]
  exact s.ord.sum_comp (fun j => 1 / idx j)

end Info.Rank
