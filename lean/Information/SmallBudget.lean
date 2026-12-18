import Information.Prediction
import Information.ScaleInteraction
noncomputable section
open Filter Topology
namespace Info.Scale

theorem one_extra (m : ℕ) :
    pm (J (powTwo m)) (powTwo (m+1)) = 1/2 ∧
    pm (J (powTwo (m+1))) (powTwo (m+1)) = 1 := by
  rw [reference_pm,reference_pm]
  change min 1 (((2^m:ℕ):ℝ)/((2^(m+1):ℕ):ℝ)) = 1/2 ∧ min 1 (((2^(m+1):ℕ):ℝ)/((2^(m+1):ℕ):ℝ)) = 1
  push_cast
  rw [div_self (by positivity),min_self,pow_succ (2:ℝ)]
  have he : (2:ℝ)^m/(2^m*2) = 1/2 := by field_simp
  rw [he,min_eq_right (by norm_num)]
  simp

theorem same_rate_extra (R : ℝ) :
    FirstEquiv (fun n => J (powTwo (⌊(n:ℝ)*R⌋₊+1))) (ref R) := by
  apply Prediction.pad (h:=fun _ => 1)
  · simp only [Nat.cast_one]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  intro n
  unfold Prediction.m
  omega

theorem intermediate (A : SeriesChan) {R : ℝ} (hr : 0 ≤ R) (hl : Ctx A < (R:EReal))
    (hu : (R:EReal) < Csim A) : ¬First A (ref R) ∧ ¬First (ref R) A := by
  rw [(rate_references A hr).1,(rate_references A hr).2]
  exact ⟨not_le_of_gt hl,not_le_of_gt hu⟩

theorem strict_gap (A : SeriesChan) (h : Ctx A < Csim A) :
    ∃ R : ℝ, 0 ≤ R ∧ Ctx A < (R:EReal) ∧ (R:EReal) < Csim A ∧
      ¬First A (ref R) ∧ ¬First (ref R) A := by
  obtain ⟨r,hl,hu⟩ := EReal.exists_between_coe_real h
  have hr := EReal.coe_le_coe_iff.mp ((EReal.coe_zero.le.trans (ctx_nonnegative A)).trans hl.le)
  exact ⟨r,hr,hl,hu,intermediate A hr hl hu⟩
end Info.Scale
