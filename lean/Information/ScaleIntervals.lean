import Information.ScaleRound

/-! Proposition 12, comparisons.tex:42-60. -/
noncomputable section
open Filter
open scoped Topology Classical
namespace Info.Scale

def alphaRatio (A : Chan) (n : ℕ+) := ((a (tag A n)).val : ℝ) / n.val
def betaRatio (A : Chan) (n : ℕ+) := ((b (tag A n)).val : ℝ) / n.val

theorem alphaRatio_eq (A : Chan) (n : ℕ+) : alphaRatio A n = ((a A).val : ℝ) := by
  have hp : (n.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr n.pos).ne'
  rw [alphaRatio, a_tag, Nat.cast_mul, mul_div_cancel_left₀ _ hp]

theorem alpha_sup (A : Chan) : ((a A).val : ℝ) = sSup (Set.range (alphaRatio A)) := by
  have he : alphaRatio A = fun _ => ((a A).val : ℝ) := funext (alphaRatio_eq A)
  rw [he, Set.range_const, csSup_singleton]

theorem beta_ge (A : Chan) (n : ℕ+) : r A ≤ betaRatio A n := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr n.pos : (0:ℝ) < n.val)).mpr
  rw [mul_comm]
  exact b_tag_lower A n

theorem beta_tendsto (A : Chan) : Tendsto (betaRatio A) atTop (𝓝 (r A)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (((dim A : ℝ) - (a A).val) / ε)
  filter_upwards [eventually_ge_atTop (⟨k+1,Nat.succ_pos _⟩ : ℕ+)] with n hn
  have hnk : k ≤ n.val := (Nat.le_succ k).trans hn
  have hb := (div_lt_iff₀ hε).mp (hk.trans_le (Nat.cast_le.mpr hnk))
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (beta_ge A n)), sub_lt_iff_lt_add]
  apply (div_lt_iff₀ (Nat.cast_pos.mpr n.pos : (0:ℝ) < n.val)).mpr
  linarith [b_tag_upper A n]

theorem beta_inf (A : Chan) : r A = sInf (Set.range (betaRatio A)) := by
  apply le_antisymm
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    exact beta_ge A n
  · have hb : BddBelow (Set.range (betaRatio A)) := by
      refine ⟨r A, ?_⟩
      rintro _ ⟨n,rfl⟩
      exact beta_ge A n
    exact ge_of_tendsto (beta_tendsto A) (Eventually.of_forall fun n =>
      csInf_le hb (Set.mem_range_self n))

def Weak (f : Chan → ℝ) := references.Cal f ∧ Homogeneous f

theorem additive_weak {f : Chan → ℝ} (hf : M f) : Weak f :=
  ⟨hf.1, additive_tag hf.1.1 hf.2⟩

theorem weak_bounds (A : Chan) {f : Chan → ℝ} (hf : Weak f) :
    f A ∈ Set.Icc ((a A).val : ℝ) (r A) := by
  constructor
  · rw [← low_eq]
    exact (references.cal_bounds A hf.1).1
  · rw [beta_inf A]
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    have hb := (references.cal_bounds (tag A n) hf.1).2
    rw [high_eq, hf.2] at hb
    apply (le_div_iff₀ (Nat.cast_pos.mpr n.pos : (0:ℝ) < n.val)).mpr
    rw [mul_comm]
    exact hb

theorem additive_value {A : Chan} {z : ℝ} (hz : z ∈ Set.Icc ((a A).val : ℝ) (r A)) :
    ∃ f, M f ∧ f A = z := by
  obtain ⟨q,hq,he⟩ := blend_exists hz.1 hz.2
  exact ⟨_, blend_M low_M r_M hq, by rw [blend, low_eq]; exact he⟩

theorem additive_interval (A : Chan) :
    {z | ∃ f, M f ∧ f A = z} = Set.Icc ((a A).val : ℝ) (r A) := by
  ext z
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact weak_bounds A (additive_weak hf)
  · exact additive_value

theorem weak_interval (A : Chan) :
    {z | ∃ f, Weak f ∧ f A = z} = Set.Icc ((a A).val : ℝ) (r A) := by
  ext z
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact weak_bounds A hf
  · intro h
    obtain ⟨f,hf,he⟩ := additive_value h
    exact ⟨f,additive_weak hf,he⟩

theorem scalar_range (A : Chan) :
    {z | ∃ f, references.Cal f ∧ f A = z} = Set.Icc ((a A).val : ℝ) ((b A).val : ℝ) ∧
    {z | ∃ f, M f ∧ f A = z} = Set.Icc ((a A).val : ℝ) (r A) ∧
    (∀ n : ℕ+, ((b (tag A n)).val : ℝ) - n.val * r A ∈
      Set.Icc 0 ((dim A : ℝ) - (a A).val)) ∧
    {z | ∃ f, Weak f ∧ f A = z} = Set.Icc ((a A).val : ℝ) (r A) ∧
    ((a A).val : ℝ) = sSup (Set.range (alphaRatio A)) ∧
    r A = sInf (Set.range (betaRatio A)) ∧
    Tendsto (betaRatio A) atTop (𝓝 (r A)) :=
  ⟨exact_interval A, additive_interval A, fun n => ⟨sub_nonneg.mpr (b_tag_lower A n),
    b_tag_upper A n⟩, weak_interval A, alpha_sup A, beta_inf A, beta_tendsto A⟩

end Info.Scale
