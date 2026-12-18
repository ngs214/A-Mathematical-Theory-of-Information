import Information.BlockOrbit
noncomputable section
open Finset
open scoped Classical
namespace Info
variable {M : ℕ} {I Y : Type} [Fintype Y]
def OptimalMany (D : ℕ) (A : Channel I Y) (p : Law (Fin M)) : Prop :=
  (∀ (L : ℕ) (R : Type) [Fintype R] (w : Law R)
    (e : R → Fin M → I) (d : R → Y → Finset (Fin M)),
    (∀ r y, (d r y).card ≤ L) →
    (∑ r, w.p r * score p A (e r) (d r)) ≤ firstMass p (D * L)) ∧
  ∃ e : Fin M → I, ∀ L : ℕ, ∃ d : Y → Finset (Fin M),
    (∀ y, (d y).card ≤ L) ∧ score p A e d = firstMass p (D * L)


theorem many_lists {D : ℕ} (hD : 0 < D) (A : Channel I Y) (p : Law (Fin M)) (hp : Antitone p.p)
    (enc : Fin D → I) (readBit : Y → Fin D)
    (clean : ∀ b y, readBit y ≠ b → (A (enc b)).p y = 0)
    (c : ℝ) (hc : 0 ≤ c) (hb : ∀ i y, (A i).p y ≤ c)
    (cap : Fintype.card Y * c = D) : OptimalMany D A p := by
  constructor
  · intro L R fR w e d hd
    apply w.avg_le
    intro r
    apply top_bound p hp _ _ _ (fun _ => Law.mass_le _ _)
    · apply (budget A (e r) (d r) (hd r) hc hb).trans
      push_cast
      rw [← cap]
      exact le_of_eq (by ring)
    · intro i
      exact sum_nonneg fun _ _ => Law.nonneg _ _
  · let bit (i : Fin M) : Fin D := ⟨i.val % D, Nat.mod_lt _ hD⟩
    refine ⟨enc ∘ bit, fun L => ?_⟩
    let Dlist (y : Y) := univ.filter fun i : Fin M => i.val < D * L ∧ bit i = readBit y
    refine ⟨Dlist, fun y => ?_, ?_⟩
    · have inj : Set.InjOn (fun i : Fin M => i.val / D) (Dlist y) := by
        intro i hi j hj he
        have h := congrArg Fin.val (((mem_filter.mp hi).2.2).trans ((mem_filter.mp hj).2.2).symm)
        change i.val % D = j.val % D at h
        apply Fin.ext
        dsimp at he
        exact (Nat.mod_add_div i.val D).symm.trans (by rw [h,he,Nat.mod_add_div])
      have sub : (Dlist y).image (fun i => i.val / D) ⊆ range L := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        have := (mem_filter.mp hi).2.1
        rw [mem_range]
        exact (Nat.div_lt_iff_lt_mul hD).mpr (by rwa [Nat.mul_comm])
      simpa [card_image_of_injOn inj] using card_le_card sub
    · unfold score firstMass Law.mass
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      unfold hit Law.mass
      rw [sum_filter]
      by_cases hi : i.val < D * L
      · rw [if_pos hi]
        have hh : ∀ y, (if i ∈ Dlist y then (A ((enc ∘ bit) i)).p y else 0) =
            (A ((enc ∘ bit) i)).p y := by
          intro y
          split
          · rfl
          · next h =>
            exact (clean (bit i) y (fun he => h (mem_filter.mpr ⟨mem_univ _,hi,he.symm⟩))).symm
        simp only [hh, Law.total, mul_one]
      · simp [Dlist, hi]


namespace Block
theorem many_four (n : ℕ) (p : Law (Fin M)) (hp : Antitone p.p) :
    OptimalMany (2^n) (W n) p ∧ OptimalMany (2^n) (idChan (Fin (2^n))) p := by
  let e := Fintype.equivFinOfCardEq (α:=Fin n → Fin 2) (n:=2^n)
    (by simp [Fintype.card_fun])
  constructor
  · refine many_lists (by positivity) _ _ hp (fun a i => splitPair (e.symm a i))
      (fun y => e (fun i => whichHalf (y i))) ?_ (stepSize n) (by unfold stepSize; positivity) ?_ ?_
    · intro a y hy
      have he : ¬correct (fun i => splitPair (e.symm a i)) y := by
        intro h
        have hh : ∀ b y, y ∈ (splitPair b).val → whichHalf y = b := by decide
        have hf : (fun i => whichHalf (y i)) = e.symm a := funext fun i => hh _ _ (h i)
        exact hy ((congrArg e hf).trans (e.apply_symm_apply a))
      exact if_neg he
    · intro x y
      simp only [W]
      split <;> simp [stepSize] <;> positivity
    rw [answers]
    push_cast
    rw [stepSize,← mul_pow]
    norm_num
  refine many_lists (by positivity) _ _ hp id id ?_ 1 zero_le_one ?_ ?_
  · intro a b h
    exact if_neg (Ne.symm h)
  · intro i j
    simp [idChan,Law.pure];split <;> norm_num
  simp

theorem equal_mass [NeZero M] (k : ℕ) :
    firstMass (uniform (Fin M)) k = min 1 ((k:ℝ)/M) := by
  have he : (univ.filter (fun i : Fin M => i.val < k)).card = min M k := by
    by_cases h : k < M
    · have hg : (univ.filter (fun i : Fin M => i.val < k)) = Iio (⟨k,h⟩ : Fin M) := by
        ext i
        simp only [mem_filter,mem_univ,true_and,mem_Iio]
        rfl
      rw [hg,Fin.card_Iio,min_eq_right h.le]
    · have hh : ∀ i : Fin M, i.val < k := fun i => i.isLt.trans_le (le_of_not_gt h)
      simp [hh,min_eq_left (le_of_not_gt h)]
  rw [firstMass,Law.mass]
  simp only [uniform,Fintype.card_fin,sum_const,nsmul_eq_mul,he,Nat.cast_min]
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos _)
  rw [← div_eq_mul_inv,← min_div_div_right hm.le,div_self hm.ne']
end Block
end Info
