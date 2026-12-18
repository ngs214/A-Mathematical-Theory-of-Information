import Information.Scale
import Information.ScaleMap
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Sum

/-! Exact comparisons on all finite nonempty channels, operations.tex:212–236. -/
noncomputable section
open Finset
open scoped Classical
namespace Info.Scale

structure Chan where
  X : Type
  Y : Type
  [fx : Fintype X]
  [fy : Fintype Y]
  [nx : Nonempty X]
  [ny : Nonempty Y]
  W : Channel X Y

attribute [instance] Chan.fx Chan.fy Chan.nx Chan.ny

instance : Preorder Chan where
  le A B := Sim B.W A.W
  le_refl A := sim_refl A.W
  le_trans _ _ _ h k := sim_trans k h

def J (n : ℕ+) : Chan := ⟨Fin n, Fin n, idChan (Fin n)⟩

variable {X Y R : Type} [Fintype X] [Fintype Y] [Fintype R]

theorem positive (p : Law X) : ∃ i, 0 < p.p i := by
  by_contra! h
  have hsum := sum_nonpos (s := univ) (fun i _ => h i)
  rw [p.total] at hsum
  exact not_le_of_gt one_pos hsum

theorem map_on_support (p : Law X) (f : X → Y) {i : X} (hi : 0 < p.p i) :
    0 < (p.map f).p (f i) := by
  refine lt_of_lt_of_le ?_ (single_le_sum
    (f := fun j => if f j = f i then p.p j else 0)
    (fun j _ => by dsimp; split <;> simp [p.nonneg]) (mem_univ i))
  simpa using hi

theorem sim_support {A B : Chan} (p : Law R) (e : R → A.X → B.X)
    (d : R → B.Y → A.Y)
    (h : ∀ x y, (A.W x).p y = ∑ r, p.p r * ((B.W (e r x)).map (d r)).p y)
    {r : R} (hr : 0 < p.p r) {x : A.X} {y : B.Y}
    (hy : 0 < (B.W (e r x)).p y) : 0 < (A.W x).p (d r y) := by
  rw [h]
  exact lt_of_lt_of_le (mul_pos hr (map_on_support _ _ hy))
    (single_le_sum (f := fun t => p.p t * ((B.W (e t x)).map (d t)).p (d r y))
      (fun t _ => mul_nonneg (p.nonneg _) (Law.nonneg _ _)) (mem_univ r))

def Sep (A : Chan) (s : Finset A.X) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ y, 0 < (A.W i).p y → 0 < (A.W j).p y → i = j

theorem best_exists (A : Chan) :
    ∃ s, Sep A s ∧ ∀ t, Sep A t → t.card ≤ s.card := by
  let S := univ.filter (Sep A)
  obtain ⟨s, hs, hmax⟩ := exists_max_image S card
    ⟨∅, by simp [S, Sep]⟩
  exact ⟨s, (mem_filter.mp hs).2, fun t ht => hmax _ (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩

def best (A : Chan) := Classical.choose (best_exists A)
theorem best_sep (A : Chan) : Sep A (best A) := (Classical.choose_spec (best_exists A)).1
theorem best_ge {A : Chan} {s : Finset A.X} (h : Sep A s) : s.card ≤ (best A).card :=
  (Classical.choose_spec (best_exists A)).2 _ h

def a (A : Chan) : ℕ+ := ⟨(best A).card, by
  obtain ⟨i⟩ := A.nx
  have h : Sep A {i} := by simp [Sep]
  simpa using best_ge h⟩

theorem lower_iff (n : ℕ+) (A : Chan) : J n ≤ A ↔ n ≤ a A := by
  constructor
  · rintro ⟨R, fr, p, e, d, h⟩
    obtain ⟨r, hr⟩ := positive p
    have correct : ∀ (i : Fin n) (y : A.Y), 0 < (A.W (e r i)).p y → d r y = i := by
      intro i y hy
      have hh := sim_support (A := J n) (B := A) p e d h hr (x := i) hy
      by_contra he
      simp [J, idChan, Law.pure, Ne.symm he] at hh
    have inj : Function.Injective (e r) := by
      intro i j he
      obtain ⟨y, hy⟩ := positive (A.W (e r i))
      exact (correct i y hy).symm.trans (correct j y (he ▸ hy))
    have hs : Sep A (univ.image (e r)) := by
      intro i hi j hj y h₁ h₂
      obtain ⟨u, _, rfl⟩ := mem_image.mp hi
      obtain ⟨v, _, rfl⟩ := mem_image.mp hj
      exact congrArg (e r) ((correct u y h₁).symm.trans (correct v y h₂))
    have hb := best_ge hs
    rw [card_image_of_injective _ inj, card_univ] at hb
    change Fintype.card (Fin n) ≤ _ at hb
    rw [Fintype.card_fin] at hb
    exact hb
  · intro hn
    obtain ⟨e, hem⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin n) (s := best A) (by rw [Fintype.card_fin]; exact hn)
    let d (y : A.Y) : Fin n :=
      if h : ∃ i, 0 < (A.W (e i)).p y then h.choose else 0
    have hd (i : Fin n) (y : A.Y) (hy : 0 < (A.W (e i)).p y) : d y = i := by
      have h : ∃ j, 0 < (A.W (e j)).p y := ⟨i,hy⟩
      rw [show d y = h.choose from dif_pos h]
      exact e.injective (best_sep A _ (hem ⟨_,rfl⟩) _ (hem ⟨_,rfl⟩) y h.choose_spec hy)
    change Sim A.W (idChan (Fin n))
    apply sim_pure e d
    intro i j
    letI : DecidableEq (Fin n) := Classical.typeDecidableEq _
    have ht (y : A.Y) : (if d y = j then (A.W (e i)).p y else 0) =
        if i = j then (A.W (e i)).p y else 0 := by
      rcases ((A.W (e i)).nonneg y).eq_or_lt with hb|hb
      · simp [← hb]
      · rw [hd i y hb]
    simp only [Law.map, ht, ← ite_sum_zero, Law.total, idChan, Law.pure]

theorem a_ref (n : ℕ+) : a (J n) = n := by
  refine le_antisymm ?_ ((lower_iff n (J n)).mp le_rfl)
  have h := card_le_univ (best (J n))
  change _ ≤ Fintype.card (Fin n) at h
  rw [Fintype.card_fin] at h
  exact h

theorem J_ord (n m : ℕ+) : J n ≤ J m ↔ n ≤ m := by rw [lower_iff, a_ref]

theorem a_mono : Monotone a := by
  intro A B h
  exact (lower_iff _ _).mp (((lower_iff _ _).mpr le_rfl).trans h)

theorem map_id (d : X → Y) (x : X) (y : Y) :
    ((idChan X x).map d).p y = if d x = y then 1 else 0 := by
  simp only [idChan, Law.map, Law.pure]
  rw [sum_eq_single x]
  · simp
  · intro z _ h
    simp [Ne.symm h]
  · simp

theorem of_maps {A : Chan} (n : ℕ+) (p : Law R) (f : R → A.X → A.Y)
    (h : Realizes A.W p f)
    (bound : ∀ r, 0 < p.p r → (univ.image (f r)).card ≤ n) : A ≤ J n := by
  have hc (r : R) : ∃ (e : A.X → Fin n) (d : Fin n → A.Y),
      0 < p.p r → ∀ x, d (e x) = f r x := by
    by_cases hr : 0 < p.p r
    · let s := univ.image (f r)
      obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := ↥s) (β := Fin n)
        (by rw [Fintype.card_coe, Fintype.card_fin]; exact bound r hr)
      let e (x : A.X) : ↥s := ⟨f r x, mem_image_of_mem _ (mem_univ _)⟩
      haveI : Nonempty ↥s := ⟨e (Classical.choice A.nx)⟩
      refine ⟨g ∘ e, fun i => (Function.invFun g i).val, fun _ x => ?_⟩
      exact congrArg Subtype.val (Function.leftInverse_invFun g.injective (e x))
    · exact ⟨fun _ => 0, fun _ => Classical.choice A.ny, fun hh => (hr hh).elim⟩
  choose e d he using hc
  change Sim (idChan (Fin n)) A.W
  refine ⟨R, inferInstance, p, e, d, fun x y => ?_⟩
  rw [h x y]
  apply sum_congr rfl
  intro r _
  rw [map_id]
  rcases (p.nonneg r).eq_or_lt with hr|hr
  · simp [← hr]
  · simp [he r hr x]

theorem upper_exists (A : Chan) : ∃ n : ℕ+, A ≤ J n :=
  ⟨⟨Fintype.card A.Y, Fintype.card_pos⟩, of_maps _ _ _ (table_realizes A.W)
    (fun _ _ => card_le_univ _)⟩

def references : Ref Chan ℕ+ where
  J := J
  t n := (n.val : ℝ)
  ord n m := by rw [J_ord, Nat.cast_le]; rfl
  below A := ⟨a A, (lower_iff _ _).mpr le_rfl⟩
  above := upper_exists

theorem min_exists (A : Chan) :
    ∃ n : ℕ+, A ≤ J n ∧ ∀ m, A ≤ J m → n ≤ m := by
  have ha : ∃ n : ℕ, ∃ hn : 0 < n, A ≤ J ⟨n, hn⟩ := by
    obtain ⟨n, h⟩ := upper_exists A
    exact ⟨_, n.property, h⟩
  obtain ⟨hn, h⟩ := Nat.find_spec ha
  exact ⟨⟨_,hn⟩, h, fun m hm => Nat.find_min' ha ⟨m.property, hm⟩⟩

def b (A : Chan) := Classical.choose (min_exists A)
theorem upper_iff (A : Chan) (n : ℕ+) : A ≤ J n ↔ b A ≤ n :=
  ⟨(Classical.choose_spec (min_exists A)).2 n,
    fun h => (Classical.choose_spec (min_exists A)).1.trans ((J_ord _ _).mpr h)⟩

theorem low_eq (A : Chan) : references.low A = ((a A).val : ℝ) := by
  apply le_antisymm
  · apply csSup_le (references.lower_nonempty A)
    rintro _ ⟨i, hi, rfl⟩
    exact Nat.cast_le.mpr ((lower_iff _ _).mp hi)
  · exact le_csSup (references.lower_bdd A) ⟨a A, (lower_iff _ _).mpr le_rfl, rfl⟩

theorem high_eq (A : Chan) : references.high A = ((b A).val : ℝ) := by
  apply le_antisymm
  · exact csInf_le (references.upper_bdd A) ⟨b A, (upper_iff _ _).mpr le_rfl, rfl⟩
  · apply le_csInf (references.upper_nonempty A)
    rintro _ ⟨i, hi, rfl⟩
    exact Nat.cast_le.mpr ((upper_iff _ _).mp hi)

/-- Proposition 12, first interval, for the simulation preorder. -/
theorem exact_interval (A : Chan) :
    {z | ∃ f, references.Cal f ∧ f A = z} =
      Set.Icc ((a A).val : ℝ) ((b A).val : ℝ) := by
  rw [references.interval A, low_eq, high_eq]

end Info.Scale
