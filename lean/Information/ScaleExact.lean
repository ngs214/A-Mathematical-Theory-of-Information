import Information.ScaleTag

/-! Theorem 8 for the actual simulation relation, comparisons.tex:118–134.
    The quantification over all additive measures uses all finite channels.
    In contrast a complete scalar is only required on S. -/
noncomputable section
open scoped Classical
namespace Info.Scale

def Complete (S : Set Chan) (f : S → ℝ) :=
  ∀ A B : S, A.val ≤ B.val ↔ f A ≤ f B

def HasScalar (S : Set Chan) := ∃ f, Complete S f
def Total (S : Set Chan) := ∀ A ∈ S, ∀ B ∈ S, A ≤ B ∨ B ≤ A
def Next (S : Set Chan) := ∀ A ∈ S, A ≤ J (a A + 1) ∨ J (a A + 1) ≤ A
def Tight (S : Set Chan) := ∀ A ∈ S, r A = ((a A).val : ℝ)
def Noiseless (S : Set Chan) := ∀ A ∈ S, A ≤ J (a A) ∧ J (a A) ≤ A
def Agree (S : Set Chan) := ∀ A ∈ S, ∀ f g, M f → M g → f A = g A

def ContainsJ (S : Set Chan) := ∀ n, J n ∈ S
def UnboundedTags (S : Set Chan) :=
  ∀ A ∈ S, ∀ k : ℕ, ∃ n : ℕ+, k ≤ n.val ∧ tag A n ∈ S

def canonical (S : Set Chan) (A : S) : ℝ := bits ((a A.val).val : ℝ)
def CalComplete {S : Set Chan} (hJ : ContainsJ S) (f : S → ℝ) :=
  Complete S f ∧ ∀ n, f ⟨J n,hJ n⟩ = bits (n.val : ℝ)

variable {S : Set Chan}

theorem complete_total (h : HasScalar S) : Total S := by
  obtain ⟨f,h⟩ := h
  intro A hA B hB
  exact (le_total (f ⟨A,hA⟩) (f ⟨B,hB⟩)).imp (h _ _).mpr (h _ _).mpr

theorem total_next (hJ : ContainsJ S) (h : Total S) : Next S :=
  fun A hA => h _ hA _ (hJ _)

theorem next_tight (hT : UnboundedTags S) (h : Next S) : Tight S := by
  intro A hA
  apply le_antisymm _ (a_le_r A)
  by_contra! hlt
  have hp := sub_pos.mpr hlt
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (r A - ((a A).val : ℝ)))
  obtain ⟨n,hn,ht⟩ := hT A hA k
  have hh := (div_lt_iff₀ hp).mp (hk.trans_le (Nat.cast_le.mpr hn))
  rcases h _ ht with hu|hu
  · have hg := reference_bound (n:=n) hu
    rw [PNat.add_coe, a_tag] at hg
    change _ ≤ ((n.val * (a A).val + 1 : ℕ) : ℝ) at hg
    push_cast at hg
    linarith
  · have he : (a (tag A n)).val + 1 ≤ (a (tag A n)).val := (lower_iff _ _).mp hu
    exact Nat.not_succ_le_self _ he

theorem tight_noiseless (h : Tight S) : Noiseless S :=
  fun A hA => ⟨eq_reverse (h A hA), (lower_iff _ _).mpr le_rfl⟩

theorem noiseless_cal (hJ : ContainsJ S) (h : Noiseless S) :
    CalComplete hJ (canonical S) := by
  constructor
  · intro A B
    have ha := h _ A.property
    have hb := h _ B.property
    have pa : 0 < ((a A.val).val : ℝ) := Nat.cast_pos.mpr (a A.val).pos
    have pb : 0 < ((a B.val).val : ℝ) := Nat.cast_pos.mpr (a B.val).pos
    rw [canonical, canonical, bits, bits, Real.logb_le_logb (by norm_num) pa pb, Nat.cast_le]
    exact ⟨fun e => a_mono e, fun e => ha.1.trans (((J_ord _ _).mpr e).trans hb.2)⟩
  · intro n
    simp only [canonical, a_ref]

theorem noiseless_agree (h : Noiseless S) : Agree S := by
  intro A hA f g hf hg
  rw [mono_eq hf.1.1 (h _ hA), mono_eq hg.1.1 (h _ hA)]
  exact (hf.1.2 _).trans (hg.1.2 _).symm

theorem agree_tight (h : Agree S) : Tight S :=
  fun A hA => (h A hA _ _ r_M low_M).trans (low_eq A)

theorem complete_unique (hJ : ContainsJ S) (h : Noiseless S)
    {f : S → ℝ} (hf : CalComplete hJ f) : f = canonical S := by
  funext A
  let B : S := ⟨J (a A.val),hJ _⟩
  have he := h _ A.property
  exact (le_antisymm ((hf.1 A B).mp he.1) ((hf.1 B A).mp he.2)).trans (hf.2 _)

/-- Each of conditions ii through vi equivalent to i. -/
theorem scalar_exact (hJ : ContainsJ S) (hT : UnboundedTags S) :
    (HasScalar S ↔ Total S) ∧
    (HasScalar S ↔ Next S) ∧
    (HasScalar S ↔ Tight S) ∧
    (HasScalar S ↔ Noiseless S) ∧
    (HasScalar S ↔ Agree S) ∧
    (HasScalar S → CalComplete hJ (canonical S) ∧
      ∀ f, CalComplete hJ f → f = canonical S) := by
  have ct : HasScalar S → Tight S := next_tight hT ∘ total_next hJ ∘ complete_total
  have nc : Noiseless S → HasScalar S := fun h => ⟨_,(noiseless_cal hJ h).1⟩
  have tc := nc ∘ tight_noiseless
  exact ⟨⟨complete_total, tc ∘ next_tight hT ∘ total_next hJ⟩,
    ⟨total_next hJ ∘ complete_total, tc ∘ next_tight hT⟩,
    ⟨ct,tc⟩, ⟨tight_noiseless ∘ ct,nc⟩,
    ⟨noiseless_agree ∘ tight_noiseless ∘ ct,tc ∘ agree_tight⟩,
    fun h => ⟨noiseless_cal hJ (tight_noiseless (ct h)),
      fun _ => complete_unique hJ (tight_noiseless (ct h))⟩⟩

end Info.Scale
