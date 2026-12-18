import Information.RetainedFirst

noncomputable section
open Finset
open scoped Classical
namespace Info.Scale.Retained
variable {N b : ℕ} [NeZero N]

abbrev Enc (A : Chan) (N b : ℕ) :=
  (i : Fin N) → Fin (powTwo (i.val+1+b)) → A.X

def code (A : Chan) (E : Enc A N b) (s : Plan N b) (v : Block N) :=
  E v.1 ((relabel s v.1).symm v.2).val

def earned (A : Chan) (w : ℕ → ℝ) (E : Enc A N b) (a : A.Y → Labels N b)
    (s : Plan N b) (y : A.Y) :=
  let v := decode s (a y)
  pairWeight w v * (A.W (code A E s v)).p y

def coeff (A : Chan) (w : ℕ → ℝ) (E : Enc A N b) (a : A.Y → Labels N b)
    (y : A.Y) (i : Fin N) :=
  w i.val / (2:ℝ)^(i.val+1) * (A.W (E i (a y i))).p y

lemma lower_point (A : Chan) (w : ℕ → ℝ) (E : Enc A N b) (a : A.Y → Labels N b)
    (s : Plan N b) (y : A.Y) (hw : ∀ i : ℕ, i < N → 0 ≤ w i) :
    ∑ i, coeff A w E a y i * before (a y) i s ≤ earned A w E a s y := by
  have hc (i : Fin N) : 0 ≤ coeff A w E a y i :=
    mul_nonneg (div_nonneg (hw _ i.isLt) (by positivity)) (Law.nonneg _ _)
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound_win (a y) i s) (hc i)).trans ?_
  by_cases h : ∃ i, wins (a y) i s
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single i]
    · rw [if_pos hi,mul_one]
      unfold earned
      dsimp only
      rw [decode_wins s (a y) hi]
      simp [pairWeight,code,coeff]
    · intro j _ hj
      have hn : ¬ wins (a y) j s := by
        intro hj'
        rcases lt_or_gt_of_ne hj with h|h
        · exact hi.2 j h hj'.1
        · exact hj'.2 i h hi.1
      rw [if_neg hn,mul_zero]
    · simp
  · push_neg at h
    simp only [h,if_false,mul_zero,sum_const_zero]
    exact mul_nonneg (div_nonneg (hw _ (decode s (a y)).1.isLt) (by positivity)) (Law.nonneg _ _)

theorem construction (A : Chan) (N b : ℕ) [NeZero N] (w : ℕ → ℝ) (hw : ∀ i : ℕ, i < N → 0 ≤ w i) :
    ∃ (E : Enc A N b) (a : A.Y → Labels N b) (s : Plan N b),
      (∀ i, hit A (powTwo (i.val+1+b)) (E i) (fun y => a y i) = survival A (i.val+1+b)) ∧
      (∑ i ∈ range N, w i * survival A (i+1+b)) * (1-((N:ℝ)-1)/(2:ℝ)^b) ≤
        avg (lottery N b) (fun r => ∑ y, earned A w E a r y) ∧
      avg (lottery N b) (fun r => ∑ y, earned A w E a r y) ≤ ∑ y, earned A w E a s y ∧
      (∑ y, earned A w E a s y) ≤ hidden A N w := by
  choose E D hd using fun i : Fin N => (pm_best A (powTwo (i.val+1+b))).1
  let a : A.Y → Labels N b := fun y i => D i y
  obtain ⟨s,hs⟩ := at_peak (fun r => ∑ y, earned A w E a r y)
  refine ⟨E,a,s,fun i => (hd i).symm,?_,?_,?_⟩
  · let F := 1-((N:ℝ)-1)/(2:ℝ)^b
    calc
      _ = ∑ y, ∑ i, coeff A w E a y i * (1/(2:ℝ)^b * F) := by
        rw [sum_comm (s:=univ (α:=A.Y)),← Fin.sum_univ_eq_sum_range,sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [survival,hd i,hit,show (powTwo (i.val+1+b)).val = 2^(i.val+1+b) from rfl]
        simp only [coeff, a, ← sum_mul, ← mul_sum,Nat.cast_pow,Nat.cast_ofNat]
        rw [pow_add (2:ℝ) (i.val+1) b]
        unfold F
        ring
      _ = ∑ y, avg (lottery N b) (fun r => ∑ i, coeff A w E a y i * before (a y) i r) := by
        refine sum_congr rfl fun y _ => ?_
        unfold F
        conv_lhs =>
          arg 2
          ext i
          rw [← mean_before (a y) i]
        simp only [avg,mul_sum]
        rw [sum_comm (s:=univ (α:=Plan N b))]
        exact sum_congr rfl fun i _ => sum_congr rfl fun r _ => mul_left_comm _ _ _
      _ ≤ ∑ y, avg (lottery N b) (fun r => earned A w E a r y) :=
        sum_le_sum fun y _ => avg_mono _ fun r _ => lower_point A w E a r y hw
      _ = _ := by simp only [avg,mul_sum]; rw [sum_comm]
  · apply Law.avg_le
    intro r
    exact (le_peak _ r).trans_eq hs
  · rw [hidden,dif_pos (NeZero.pos N)]
    refine le_trans ?_ (le_peak _ (code A E s))
    exact sum_le_sum fun y _ => le_peak (fun u => pairWeight w u * (A.W (code A E s u)).p y) (decode s (a y))

end Info.Scale.Retained
