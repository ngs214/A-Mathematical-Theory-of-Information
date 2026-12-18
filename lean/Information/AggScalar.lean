import Information.AggCount
noncomputable section
open Filter Topology Real
namespace Info.Agg

variable {F : Score}

theorem S_pos (F : Score) (A : Block) : 0 < S F A := rpow_pos_of_pos (by norm_num) _

theorem S_log (hb : b F ≠ 0) (A : Block) : F A = b F * logb 2 (S F A) := by
  unfold S
  rw [logb_rpow (by norm_num) (by norm_num),mul_div_cancel₀ _ hb]

theorem S_add (hn : F [unit] = 0) (hb : b F ≠ 0) (h : AxB F)
    {A B : Block} (ha : A ≠ []) (hB : B ≠ []) :
    S F (A++B) = S F A + S F B := by
  let G : Score := fun X => F X / b F
  have hg : AxB G := by
    simpa [G,div_eq_mul_inv,mul_comm] using h.smul (b F)⁻¹
  have h₁ : G [unit] = 0 := by simp [G,hn]
  have h₂ : G [unit,unit] = 1 := div_self hb
  exact val_add hg h₁ h₂ ha hB

theorem powers_of_axioms (hn : F [unit] = 0) (hb : b F ≠ 0) (hA : AxA F)
    (hB : AxB F) : Powers F := by
  intro A ha
  refine ⟨?_,S_log hb A⟩
  have hs : ∀ x : W, S F [x] = x.val^(a F / b F) := by
    intro x
    rw [S,(axA_iff hn).mp hA x,show a F * logb 2 x.val / b F =
      logb 2 x.val * (a F / b F) by ring]
    rw [rpow_mul (by norm_num : (0:ℝ) ≤ 2),rpow_logb (by norm_num) (by norm_num) x.property]
  induction A with
  | nil => contradiction
  | cons x A ih =>
    by_cases hx : A = []
    · rw [hx,hs]
      simp [powerSum]
    change S F ([x]++A) = _
    rw [S_add hn hb hB (by simp) hx,hs,ih hx]
    simp [powerSum]

theorem Powers.axA (h : Powers F) (hn : F [unit] = 0) (hb : b F ≠ 0) : AxA F := by
  apply (axA_iff hn).mpr
  intro x
  obtain ⟨he,hs⟩ := h [x] (by simp)
  rw [hs,he]
  simp only [powerSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,logb_rpow_eq_mul_logb_of_pos x.property]
  rw [← mul_assoc,mul_div_cancel₀ _ hb]

theorem Powers.add (h : Powers F) {A B : Block} (ha : A ≠ []) (hb : B ≠ []) :
    S F (A++B) = S F A + S F B := by
  rw [(h (A++B) (by simp [ha])).1,(h A ha).1,(h B hb).1]
  simp [powerSum]

theorem Powers.axB (h : Powers F) : AxB F := by
  have ht : AxB (fun A => logb 2 (S F A)) := by
    apply upper_iff.mp
    intro A B C D ha hb hc hd d h₁ h₂
    have aux : ∀ X Y, logb 2 (S F X) - logb 2 (S F Y) ≤ d ↔
        S F X ≤ (2:ℝ)^d * S F Y := by
      intro X Y
      rw [← logb_div (S_pos _ _).ne' (S_pos _ _).ne',
        logb_le_iff_le_rpow (by norm_num) (div_pos (S_pos _ _) (S_pos _ _)),
        div_le_iff₀ (S_pos _ _)]
    rw [aux,h.add hc hd,h.add ha hb,mul_add]
    exact add_le_add ((aux _ _).mp h₁) ((aux _ _).mp h₂)
  intro A B C D ha hb hc hd
  have k := ht.smul (b F) A B C D ha hb hc hd
  simpa only [← (h A ha).2,← (h B hb).2,← (h C hc).2,← (h D hd).2,
    ← (h (A++B) (by simp [ha])).2,← (h (C++D) (by simp [hc])).2] using k

/-- Measurement 251–255, unrestricted signs of a and b, including a = 0. -/
theorem scalar (hn : F [unit] = 0) (hb : b F ≠ 0) :
    AxA F ∧ AxB F ↔ Powers F :=
  ⟨fun h => powers_of_axioms hn hb h.1 h.2,fun h => ⟨h.axA hn hb,h.axB⟩⟩

theorem axA_of_scale (hn : F [unit] = 0) (hs : ScaleLaw F) : AxA F := by
  apply (axA_iff hn).mpr
  intro t
  simpa [scale,hn] using hs t [unit] (by simp)

/-- Measurement 256–257. Empty surrounding lists are allowed in Preserves. -/
theorem scalar_order (hn : F [unit] = 0) (hb : b F ≠ 0) (ha : a F ≠ 0) :
    ScaleLaw F ∧ Preserves F ↔ Powers F := by
  constructor
  · rintro ⟨hs,ho⟩
    exact powers_of_axioms hn hb (axA_of_scale hn hs) (axB_of_scale ha hs ho)
  · intro h
    exact ⟨h.axB.scaleLaw hn (h.axA hn hb),h.axB.order⟩

theorem powerSum_unitCost (p : ℝ) (A : Block) :
    Z p (A.map (fun x => (x,unit))) = powerSum p A := by
  simp [Z,term,unit,powerSum,Function.comp_def]

theorem powerSum_zero (A : Block) : powerSum 0 A = A.length := by
  induction A with
  | nil => simp [powerSum]
  | cons x A ih =>
    simp only [powerSum,List.map_cons,List.sum_cons,rpow_zero,List.length_cons,Nat.cast_succ] at *
    rw [ih,add_comm]

theorem powerSum_reciprocal (p : ℝ) (A : Block) :
    powerSum p (A.map (ratio unit)) = powerSum (-p) A := by
  simp only [powerSum,List.map_map,Function.comp_def,ratio,unit,one_div]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [rpow_neg x.property.le,inv_rpow x.property.le]

end Info.Agg
