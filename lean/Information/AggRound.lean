import Information.AggScalar
noncomputable section
open Filter Topology Real
namespace Info.Agg
variable {F : Score}

theorem AxB.many (h : AxB F) {I : Type} (A : List I) (ha : A ≠ [])
    (U V : I → Block) (hu : ∀ i, U i ≠ []) (hv : ∀ i, V i ≠ [])
    (l r : ℝ) (he : ∀ i ∈ A, F (V i) - F (U i) ∈ Set.Icc l r) :
    F (A.flatMap V) - F (A.flatMap U) ∈ Set.Icc l r := by
  induction A with
  | nil => contradiction
  | cons i A ih =>
    have k := he i (by simp)
    by_cases hA : A = []
    · simpa [hA] using k
    have hh := ih hA (fun x hx => he x (by simp [hx]))
    have pos (W : I → Block) (hw : ∀ j, W j ≠ []) : A.flatMap W ≠ [] := by
      cases A with
      | nil => contradiction
      | cons j T => simp [hw]
    obtain ⟨u,v⟩ := h _ _ _ _ (hu i) (pos _ hu) (hv i) (pos _ hv)
    exact ⟨(le_min k.1 hh.1).trans u,v.trans (max_le k.2 hh.2)⟩

theorem duplicate_two (h : AxB F) (hn : F [unit] = 0) (ha : AxA F)
    (A : Block) (hne : A ≠ []) :
    F (scale two A) - F A = a F ∧ F (A.flatMap (fun x => [x,x])) - F A = b F := by
  constructor
  · rw [h.scaleLaw hn ha _ _ hne,show logb 2 two.val = 1 by simpa only [bits_one] using log_bits 1]
    ring
  have he := h.tensor hn ha hne (B := [unit,unit]) (by simp)
  simpa [blockTensor,scale,b] using (sub_eq_iff_eq_add'.mpr he)

def Round (A : Block) (B : Block) := ∃ mask : List (Bool × W), mask.map Prod.snd = A ∧
  mask.flatMap (fun t => if t.1 then [times two t.2] else [t.2,t.2]) = B

theorem flat_one {I : Type} (L : List I) (w : I → W) :
    L.flatMap (fun t => [w t]) = L.map w := by
  induction L <;> simp_all

theorem binary_round (h : AxB F) (hn : F [unit] = 0) (ha : AxA F)
    (A : Block) (hne : A ≠ []) :
    IsGreatest {v | ∃ B, Round A B ∧ v = |F B - F A|} (max |a F| |b F|) := by
  constructor
  · obtain ⟨h1,h2⟩ := duplicate_two h hn ha A hne
    rcases le_total |a F| |b F| with he|he
    · refine ⟨A.flatMap (fun x => [x,x]),⟨A.map (fun x => (false,x)),by simp,?_⟩,by
        rw [h2,max_eq_right he]⟩
      simp [List.flatMap_map,Function.comp_def]
    · refine ⟨scale two A,⟨A.map (fun x => (true,x)),by simp,?_⟩,by rw [h1,max_eq_left he]⟩
      simp [List.flatMap_map,Function.comp_def,scale,flat_one]
  · rintro _ ⟨B,⟨L,e,rfl⟩,rfl⟩
    have hl : L ≠ [] := fun k => hne (by rw [← e,k];rfl)
    let d := max |a F| |b F|
    have k := h.many L hl (fun t => [t.2])
      (fun t => if t.1 then [times two t.2] else [t.2,t.2])
      (fun _ => by simp) (fun _ => by dsimp only; split <;> simp) (-d) d (by
        intro t _
        obtain ⟨h1,h2⟩ := duplicate_two h hn ha [t.2] (by simp)
        dsimp only
        split
        · exact abs_le.mp (by rw [show F [times two t.2] - F [t.2] = a F from h1]; exact le_max_left _ _)
        · exact abs_le.mp (by rw [show F [t.2,t.2] - F [t.2] = b F from h2]; exact le_max_right _ _))
    have he : L.flatMap (fun t => [t.2]) = A := by rw [flat_one,e]
    rw [he] at k
    exact abs_le.mpr k

def d (p : ℝ) := max 1 |p|
def phi (p : ℝ) (A : Block) := logb 2 (powerSum p A) / d p

theorem normalize (h : AxB F) (hn : F [unit] = 0) (ha : AxA F)
    (hb : 0 < b F) (A : Block) (hne : A ≠ []) :
    F A / max |a F| |b F| = phi (a F / b F) A := by
  have he : b F * d (a F / b F) = max |a F| |b F| := by
    rw [d,mul_max_of_nonneg _ _ hb.le,mul_one,abs_div,abs_of_pos hb,mul_div_cancel₀ _ hb.ne',max_comm]
  obtain ⟨h₁,h₂⟩ := powers_of_axioms hn hb.ne' ha h A hne
  rw [← he,phi,← h₁,h₂,mul_div_mul_left _ _ hb.ne']

theorem phi_zero (A : Block) : phi 0 A = logb 2 (A.length:ℝ) := by simp [phi,d,powerSum_zero]

theorem phi_reciprocal (p : ℝ) (A : Block) : phi p (A.map (ratio unit)) = phi (-p) A := by
  simp [phi,d,powerSum_reciprocal]

theorem unit_cost (p : ℝ) (A : Block) : logb 2 (Z p (A.map (fun x => (x,unit)))) = d p * phi p A := by
  rw [powerSum_unitCost,phi,mul_div_cancel₀ _ (show 0 < d p from one_pos.trans_le (le_max_left _ _)).ne']

end Info.Agg
