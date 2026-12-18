import Information.Agg
noncomputable section
open Filter Topology Real
namespace Info.Agg

abbrev Block := List W
abbrev Score := Block → ℝ
def a (F : Score) := F [two]
def b (F : Score) := F [unit,unit]
def AxA (F : Score) : Prop :=
  (∀ t x y : W, F [times t x] - F [x] = F [times t y] - F [y]) ∧
  Near (fun t => |F [times t unit] - F [unit]|)

def AxB (F : Score) : Prop :=
  ∀ A B C D : Block, A ≠ [] → B ≠ [] → C ≠ [] → D ≠ [] →
    min (F C - F A) (F D - F B) ≤ F (C++D) - F (A++B) ∧
    F (C++D) - F (A++B) ≤ max (F C - F A) (F D - F B)

def Upper (F : Score) : Prop :=
  ∀ A B C D : Block, A ≠ [] → B ≠ [] → C ≠ [] → D ≠ [] →
    ∀ d, F C - F A ≤ d → F D - F B ≤ d → F (C++D) - F (A++B) ≤ d

def Preserves (F : Score) : Prop :=
  ∀ A B : Block, A ≠ [] → B ≠ [] → F A ≤ F B →
    ∀ L R : Block, F (L++A++R) ≤ F (L++B++R)

def scale (t : W) (A : Block) := A.map (times t)
def ScaleLaw (F : Score) : Prop :=
  ∀ (t : W) (A : Block), A ≠ [] → F (scale t A) = F A + a F * logb 2 t.val

def powerSum (p : ℝ) (A : Block) := (A.map (fun x => x.val^p)).sum
def S (F : Score) (A : Block) := (2:ℝ) ^ (F A / b F)
def Powers (F : Score) : Prop :=
  ∀ A : Block, A ≠ [] → S F A = powerSum (a F / b F) A ∧
    F A = b F * logb 2 (S F A)

variable {F : Score}

theorem upper_iff : Upper F ↔ AxB F := by
  constructor
  · intro h A B C D ha hb hc hd
    refine ⟨?_, h A B C D ha hb hc hd _ (le_max_left ..) (le_max_right ..)⟩
    have k := h C D A B hc hd ha hb (-(min (F C - F A) (F D - F B)))
      (by linarith [min_le_left (F C - F A) (F D - F B)])
      (by linarith [min_le_right (F C - F A) (F D - F B)])
    linarith
  · intro h A B C D ha hb hc hd d h₁ h₂
    exact (h A B C D ha hb hc hd).2.trans (max_le h₁ h₂)

theorem AxB.smul (h : AxB F) (r : ℝ) : AxB (fun A => r * F A) := by
  apply upper_iff.mp
  intro A B C D ha hb hc hd d h₁ h₂
  obtain ⟨h₃,h₄⟩ := h A B C D ha hb hc hd
  rw [← mul_sub] at h₁ h₂ ⊢
  rcases le_total 0 r with hr|hr
  · apply (mul_le_mul_of_nonneg_left h₄ hr).trans
    rcases max_choice (F C - F A) (F D - F B) with e|e
    · rw [e]; exact h₁
    · rw [e]; exact h₂
  · apply (mul_le_mul_of_nonpos_left h₃ hr).trans
    rcases min_choice (F C - F A) (F D - F B) with e|e
    · rw [e]; exact h₁
    · rw [e]; exact h₂

theorem AxB.change (h : AxB F) {A B C D : Block}
    (ha : A ≠ []) (hb : B ≠ []) (hc : C ≠ []) (hd : D ≠ []) {d : ℝ}
    (h₁ : F C = F A + d) (h₂ : F D = F B + d) :
    F (C++D) = F (A++B) + d := by
  have k := h A B C D ha hb hc hd
  rw [h₁,h₂,add_sub_cancel_left,add_sub_cancel_left,min_self,max_self] at k
  linarith

theorem AxB.order (h : AxB F) : Preserves F := by
  intro A B ha hb hab L R
  have k : F (L++A) ≤ F (L++B) := by
    by_cases hl : L = []
    · simpa [hl] using hab
    exact sub_nonpos.mp (upper_iff.mpr h L B L A hl hb hl ha 0
      (sub_nonpos.mpr le_rfl) (sub_nonpos.mpr hab))
  by_cases hr : R = []
  · simpa [hr] using k
  exact sub_nonpos.mp (upper_iff.mpr h (L++B) R (L++A) R (by simp [hb]) hr
    (by simp [ha]) hr 0 (sub_nonpos.mpr k) (sub_nonpos.mpr le_rfl))

theorem axB_of_scale (ha : a F ≠ 0) (hs : ScaleLaw F) (ho : Preserves F) : AxB F := by
  apply upper_iff.mp
  intro A B C D hA hB hC hD d hc hd
  let t := bits (d/a F)
  have hsc : ∀ X : Block, X ≠ [] → F (scale t X) = F X + d := by
    intro X hx
    rw [hs _ _ hx,show logb 2 t.val = d/a F from log_bits _,mul_div_cancel₀ _ ha]
  have k := ho C (scale t A) hC (by simp [scale,hA]) (by rw [hsc A hA]; linarith) [] D
  have l := ho D (scale t B) hD (by simp [scale,hB]) (by rw [hsc B hB]; linarith)
    (scale t A) []
  simp only [List.nil_append,List.append_nil] at k l
  have m := hsc (A++B) (by simp [hA])
  simp only [scale,List.map_append] at k l m
  linarith

theorem axA_iff (hn : F [unit] = 0) :
    AxA F ↔ ∀ x : W, F [x] = a F * logb 2 x.val := by
  constructor
  · rintro ⟨h,bh⟩
    apply logHomo (g := fun t => F [t])
    · intro x y
      have k := h x y unit
      rw [times_unit,hn] at k
      linarith
    · obtain ⟨M,hM⟩ := bh
      refine ⟨M, ?_⟩
      filter_upwards [hM] with t ht ht'
      have k := ht ht'
      rw [times_unit,hn,sub_zero] at k
      exact (le_abs_self _).trans k
  · intro h
    constructor
    · intro t x y
      rw [h,h x,h (times t y),h y]
      simp only [times,logb_mul t.property.ne' x.property.ne',logb_mul t.property.ne' y.property.ne']
      ring
    · have k : ContinuousAt (fun t : ℝ => |a F * logb 2 t|) 1 :=
        (continuousAt_const.mul
          ((continuousAt_id.log (by simp)).div_const (Real.log 2))).abs
      refine ⟨1, ?_⟩
      filter_upwards [k.tendsto.eventually_lt_const (show |a F * logb 2 1| < 1 by simp)]
        with t ht ht'
      rw [times_unit,hn,sub_zero,h]
      exact ht.le

theorem AxB.scaleLaw (h : AxB F) (hn : F [unit] = 0) (hA : AxA F) : ScaleLaw F := by
  intro t A hne
  have hx : ∀ x, F [times t x] = F [x] + a F * logb 2 t.val := by
    intro x
    have k := hA.1 t x unit
    rw [times_unit,hn,(axA_iff hn).mp hA t] at k
    linarith
  induction A with
  | nil => contradiction
  | cons x A ih =>
    by_cases ha : A = []
    · rw [ha]; exact hx x
    exact h.change (A := [x]) (B := A) (C := [times t x]) (D := scale t A)
      (by simp) ha (by simp) (by simp [scale,ha]) (hx x) (ih ha)

def blockTensor (A B : Block) := A.flatMap (fun x => scale x B)

theorem AxB.tensor (h : AxB F) (hn : F [unit] = 0) (hA : AxA F)
    {A B : Block} (ha : A ≠ []) (hb : B ≠ []) :
    F (blockTensor A B) = F A + F B := by
  have he : ∀ x, F (scale x B) = F [x] + F B := by
    intro x
    rw [h.scaleLaw hn hA x _ hb,(axA_iff hn).mp hA x,add_comm]
  induction A with
  | nil => contradiction
  | cons x A ih =>
    by_cases h₁ : A = []
    · simpa [h₁,blockTensor] using he x
    have h₂ : blockTensor A B ≠ [] := by
      cases A with
      | nil => contradiction
      | cons y A => simp [blockTensor,scale,hb]
    exact h.change (A := [x]) (B := A) (C := scale x B) (D := blockTensor A B)
      (by simp) h₁ (by simp [scale,hb]) h₂ (he x) (ih h₁)

end Info.Agg
