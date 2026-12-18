import Information.AggStats
import Information.AggBinary
noncomputable section
open Filter Topology Real
namespace Info.Agg

def expectedTest (k : ℕ) : Jobs → ℝ
  | [] => 0
  | x::A => x.weight * ↑(k+1) + expectedTest (k+1) A

theorem completion_unit (A : Jobs) (k : ℕ) (h : ∀ x ∈ A, x.time = 1) :
    completion (k:ℝ) A = expectedTest k A := by
  induction A generalizing k with
  | nil => rfl
  | cons x A ih =>
    rw [completion,expectedTest,h x (by simp),← ih _ (fun y hy => h y (by simp [hy]))]
    simp

theorem expectedTest_min (A : Jobs) (h : ∀ x ∈ A, x.time = 1) :
    IsLeast { c | ∃ B, B.Perm A ∧ expectedTest 0 B = c } (C A) := by
  have e (B : Jobs) (k : B.Perm A) : completion 0 B = expectedTest 0 B := by
    simpa using completion_unit B 0 (fun x hx => h x (k.mem_iff.mp hx))
  obtain ⟨⟨B,k,l⟩,m⟩ := C_min A
  exact ⟨⟨B,k,(e _ k).symm.trans l⟩,fun _ ⟨_,q,u⟩ => m ⟨_,q,(e _ q).trans u⟩⟩

theorem double_triple {g : Block → ℝ} (hp : ∀ A, A ≠ [] → 0 < g A)
    (h : AxB (logScore g)) {A B C D : Block}
    (ha : A ≠ []) (hb : B ≠ []) (hc : C ≠ []) (hd : D ≠ [])
    (k : g C = 2 * g A) (l : g D = 3 * g B) :
    g (C++D) / g (A++B) ∈ Set.Icc 2 3 := by
  have h' := h A B C D ha hb hc hd
  have hpA := hp A ha
  have hpB := hp B hb
  have hpC := hp C hc
  have hpD := hp D hd
  have hu := hp (C++D) (by simp [hc])
  have hv := hp (A++B) (by simp [ha])
  have ht := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
    (by norm_num : (2:ℝ)≤3)
  simp only [logScore,← logb_div hpC.ne' hpA.ne',← logb_div hpD.ne' hpB.ne',
    ← logb_div hu.ne' hv.ne'] at h'
  simp only [k,l,mul_div_cancel_right₀ _ hpA.ne',mul_div_cancel_right₀ _ hpB.ne',
    min_eq_left ht,max_eq_right ht] at h'
  exact ⟨(logb_le_logb (by norm_num : (1:ℝ)<2) (by norm_num) (div_pos hu hv)).mp h'.1,
    (logb_le_logb (by norm_num : (1:ℝ)<2) (div_pos hu hv) (by norm_num)).mp h'.2⟩

theorem equal_length_bound {F : Score} (hn : F [unit] = 0) (ha : AxA F) (hb : AxB F)
    {I : Type} (L : List I) (hl : L ≠ []) (x y : I → W) {M : ℝ}
    (hm : ∀ i ∈ L, |logb 2 (x i).val - logb 2 (y i).val| ≤ M) :
    |F (L.map x) - F (L.map y)| ≤ |a F| * M := by
  apply abs_le.mpr
  rw [← flat_one,← flat_one L y]
  apply hb.many L hl _ _ (fun _ => by simp) (fun _ => by simp)
  intro i hi
  apply abs_le.mp
  rw [(axA_iff hn).mp ha,(axA_iff hn).mp ha,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hm i hi) (abs_nonneg _)


end Info.Agg
