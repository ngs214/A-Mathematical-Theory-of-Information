import Information.RankHide
import Information.ScaleSubsets

noncomputable section
open Finset
open scoped Classical
namespace Info.Scale.Retained
variable {N b k : ℕ}

abbrev Sub (k b : ℕ) := choices (powTwo (k+b)) (powTwo k).val
instance subNonempty (k b : ℕ) : Nonempty (Sub k b) :=
  choice_exists (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right k b))
abbrev Plan (N b : ℕ) := (i : Fin N) → Sub (i.val+1) b
abbrev Labels (N b : ℕ) := (i : Fin N) → Fin (powTwo (i.val+1+b))

def coin (s : Sub k b) (a : Fin (powTwo (k+b))) : ℝ := if a ∈ s.val then 1 else 0

theorem acceptance (a : Fin (powTwo (k+b))) :
    avg (Info.uniform (Sub k b)) (fun s => coin s a) = 1 / (2:ℝ)^b := by
  have h := subset_inclusion (n:=powTwo k) (M:=powTwo (k+b)) a
  calc
    _ = ((powTwo k).val:ℝ)/(powTwo (k+b)).val := by
      simpa only [avg, coin, mul_ite, mul_one, mul_zero] using h
    _ = _ := by simp only [powTwo,Nat.cast_pow,Nat.cast_ofNat,pow_add]; field_simp

def lottery (N b : ℕ) : Law (Plan N b) where
  p s := ∏ i, (Info.uniform (Sub (i.val+1) b)).p (s i)
  nonneg s := prod_nonneg fun _ _ => Law.nonneg _ _
  total := by
    rw [← Fintype.prod_sum (κ:=fun i : Fin N => Sub (i.val+1) b)
        (fun i s => (Info.uniform (Sub (i.val+1) b)).p s)]
    simp [Law.total]

theorem independent (g : ∀ i : Fin N, Sub (i.val+1) b → ℝ) :
    avg (lottery N b) (fun s => ∏ i, g i (s i)) =
    ∏ i, avg (Info.uniform (Sub (i.val+1) b)) (g i) := by
  unfold avg
  rw [Fintype.prod_sum (κ:=fun i : Fin N => Sub (i.val+1) b)
    (fun i s => (Info.uniform (Sub (i.val+1) b)).p s * g i s)]
  exact sum_congr rfl fun s _ => by simp [lottery,prod_mul_distrib]

def mark (a : Labels N b) (i : Fin N) (j : Fin N) (s : Sub (j.val+1) b) :=
  if j=i then coin s (a j) else 1

theorem mark_avg (a : Labels N b) (i j : Fin N) :
    avg (Info.uniform (Sub (j.val+1) b)) (mark a i j) =
      if j=i then 1 / (2:ℝ)^b else 1 := by
  by_cases h : j=i
  · rw [if_pos h]; unfold mark; simp only [if_pos h]; exact acceptance (a j)
  · simp [avg,mark,h,Law.total]

def ok (a : Labels N b) (i : Fin N) (s : Plan N b) := coin (s i) (a i)

theorem ok_avg (a : Labels N b) (i : Fin N) :
    avg (lottery N b) (ok a i) = 1 / (2:ℝ)^b := by
  simpa only [mark_avg,mark,Fintype.prod_ite_eq',ok] using independent (mark a i)

theorem clash (a : Labels N b) {i j : Fin N} (h : i ≠ j) :
    avg (lottery N b) (fun s => ok a i s * ok a j s) =
      (1 / (2:ℝ)^b) * (1 / (2:ℝ)^b) := by
  have he (t : Fin N) :
      avg (Info.uniform (Sub (t.val+1) b)) (fun s => mark a i t s * mark a j t s) =
        (if t=i then 1 / (2:ℝ)^b else 1) * (if t=j then 1 / (2:ℝ)^b else 1) := by
    rw [← mark_avg a i t, ← mark_avg a j t]
    by_cases ht : t=i
    · subst t; simp [mark,h,avg,Law.total]
    · simp [mark,ht,avg,Law.total]
  have H := independent (fun t s => mark a i t s * mark a j t s)
  simp_rw [he] at H
  simpa only [prod_mul_distrib,mark,Fintype.prod_ite_eq',ok] using H

end Info.Scale.Retained
