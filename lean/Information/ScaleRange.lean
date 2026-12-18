import Information.ScaleCount

/-! Operations §Cancellation. A minimizing distribution on maps exists,
and average image size is monotone under arbitrary shared-randomness simulation. -/

noncomputable section
open Finset
open scoped Classical
namespace Info.Scale
variable {R T X Y Z : Type} [Fintype R] [Fintype T] [Fintype X] [Fintype Y] [Fintype Z]

def avg (p : Law R) (g : R → ℝ) := ∑ r, p.p r * g r

theorem avg_mono (p : Law R) {f g : R → ℝ} (h : ∀ r, 0 < p.p r → f r ≤ g r) :
    avg p f ≤ avg p g := by
  apply sum_le_sum
  intro i _
  rcases (p.nonneg i).eq_or_lt with e|e
  · simp [← e]
  · exact mul_le_mul_of_nonneg_left (h i e) e.le

theorem avg_congr (p : Law R) {f g : R → ℝ} (h : ∀ r, 0 < p.p r → f r = g r) :
    avg p f = avg p g :=
  le_antisymm (avg_mono p fun i hi => (h i hi).le) (avg_mono p fun i hi => (h i hi).ge)

theorem avg_const (p : Law R) (c : ℝ) : avg p (fun _ => c) = c := by
  rw [avg, ← sum_mul, p.total, one_mul]

theorem avg_prod (p : Law R) (q : Law T) (f : R × T → ℝ) :
    avg (p.prod q) f = avg p (fun i => avg q (fun j => f (i,j))) := by
  simp only [avg, Law.prod, Fintype.sum_prod_type, mul_assoc, mul_sum]

omit [Fintype X] in
theorem realizes_test {A : Channel X Y} {p : Law R} {f : R → X → Y} :
    Realizes A p f ↔ ∀ x g, avg (A x) g = avg p (fun i => g (f i x)) := by
  constructor
  · intro h x g
    simp only [avg, h x]
    exact push_avg _ _ _
  · intro h x y
    simpa [avg, Law.map, mul_ite] using h x (fun z => if z = y then 1 else 0)

theorem min_law {ι : Type} (cost : R → ℝ) (f : ι → R → ℝ) (v : ι → ℝ)
    (h : ∃ p : Law R, ∀ i, avg p (f i) = v i) :
    ∃ p : Law R, (∀ i, avg p (f i) = v i) ∧
      ∀ q : Law R, (∀ i, avg q (f i) = v i) → avg p cost ≤ avg q cost := by
  let S : Set (R → ℝ) := Set.Icc 0 1 ∩
    ({z | ∑ i, z i = 1} ∩ {z | ∀ i, ∑ j, z j * f i j = v i})
  have hs : IsCompact S := by
    apply isCompact_Icc.inter_right
    apply IsClosed.inter
    · exact isClosed_eq (continuous_finset_sum _ fun i _ => continuous_apply i) continuous_const
    · rw [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_eq
        (continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const) continuous_const
  have mem (q : Law R) (hq : ∀ i, avg q (f i) = v i) : q.p ∈ S := by
    refine ⟨⟨q.nonneg, fun i => ?_⟩, q.total, hq⟩
    exact (single_le_sum (f := q.p) (fun j _ => q.nonneg j) (mem_univ i)).trans_eq q.total
  obtain ⟨q, hq⟩ := h
  obtain ⟨z,hz,hm⟩ := hs.exists_isMinOn ⟨_, mem q hq⟩
    (f := fun z => ∑ j, z j * cost j)
    (continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const).continuousOn
  exact ⟨⟨z,hz.1.1,hz.2.1⟩, hz.2.2, fun p hp => hm (mem p hp)⟩

def rank (f : X → Y) : ℝ := ((univ.image f).card : ℝ)

theorem min_maps (A : Chan) :
    ∃ p : Law (A.X → A.Y), Realizes A.W p id ∧
      ∀ q : Law (A.X → A.Y), Realizes A.W q id → avg p rank ≤ avg q rank := by
  let wt (i : A.X × A.Y) (f : A.X → A.Y) : ℝ := if f i.1 = i.2 then 1 else 0
  let v (i : A.X × A.Y) := (A.W i.1).p i.2
  have hh (p : Law (A.X → A.Y)) : Realizes A.W p id ↔ ∀ i, avg p (wt i) = v i := by
    simp only [Realizes, Prod.forall, wt, v, Law.map, avg, mul_ite, mul_one, mul_zero, id]
    exact forall_congr' fun _ => forall_congr' fun _ => eq_comm
  obtain ⟨p,hp,hm⟩ := min_law rank wt v ⟨_, (hh _).mp (table_realizes A.W)⟩
  exact ⟨p, (hh p).mpr hp, fun q hq => hm q ((hh q).mp hq)⟩

def opt (A : Chan) := Classical.choose (min_maps A)
def r (A : Chan) := avg (opt A) rank

theorem opt_realizes (A : Chan) : Realizes A.W (opt A) id :=
  (Classical.choose_spec (min_maps A)).1

theorem r_le {A : Chan} {p : Law R} {f : R → A.X → A.Y} (h : Realizes A.W p f) :
    r A ≤ avg p (fun i => rank (f i)) := by
  have ht : Realizes A.W (p.map f) id := fun i y =>
    (h i y).trans (p.map_map f (fun g => g i) y).symm
  exact ((Classical.choose_spec (min_maps A)).2 _ ht).trans_eq (push_avg p f rank)

theorem rank_comp (f : X → Y) (d : Y → Z) (e : R → X) :
    rank (d ∘ f ∘ e) ≤ rank f := by
  apply Nat.cast_le.mpr
  rw [← image_image, ← image_image]
  exact card_image_le.trans (card_le_card (image_mono f (subset_univ _)))

theorem r_mono : Monotone r := by
  intro A B hab
  obtain ⟨T, ft, p, e, d, hs⟩ := hab
  let g (i : T × (B.X → B.Y)) := d i.1 ∘ i.2 ∘ e i.1
  have h : Realizes A.W (p.prod (opt B)) g := by
    apply realizes_test.mpr
    intro x w
    rw [avg_prod]
    simp only [avg, hs, sum_mul, mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum, push_avg]
    exact congrArg (p.p i * ·) ((realizes_test.mp (opt_realizes B)) (e i x) (w ∘ d i))
  refine (r_le h).trans ?_
  rw [avg_prod, ← avg_const p (r B)]
  apply avg_mono
  intro t _
  exact avg_mono (opt B) fun f _ => rank_comp f (d t) (e t)

theorem support {A : Chan} {p : Law R} {f : R → A.X → A.Y} (h : Realizes A.W p f)
    {i : R} (hi : 0 < p.p i) (x : A.X) : 0 < (A.W x).p (f i x) := by
  rw [h x (f i x)]
  exact map_on_support p (fun j => f j x) hi

theorem rank_ge {A : Chan} {f : A.X → A.Y} (h : ∀ x, 0 < (A.W x).p (f x)) :
    ((a A).val : ℝ) ≤ rank f := by
  have inj : Set.InjOn f (best A) := by
    intro i hi j hj he
    exact best_sep A i hi j hj (f j) (he ▸ h i) (h j)
  apply Nat.cast_le.mpr
  change (best A).card ≤ _
  rw [← card_image_of_injOn inj]
  exact card_le_card (image_mono f (subset_univ _))

theorem a_le_r (A : Chan) : ((a A).val : ℝ) ≤ r A := by
  rw [← avg_const (opt A) ((a A).val : ℝ)]
  exact avg_mono (opt A) fun f hf => rank_ge (support (opt_realizes A) hf)

theorem r_ref (n : ℕ+) : r (J n) = (n.val : ℝ) := by
  apply le_antisymm
  · rw [← avg_const (opt (J n)) (n.val : ℝ)]
    apply avg_mono
    intro f _
    apply Nat.cast_le.mpr
    have h := card_le_univ (univ.image f)
    change _ ≤ Fintype.card (Fin n) at h
    rwa [Fintype.card_fin] at h
  · simpa only [a_ref] using a_le_r (J n)

theorem r_le_b (A : Chan) : r A ≤ ((b A).val : ℝ) :=
  (r_mono ((upper_iff A _).mpr le_rfl)).trans_eq (r_ref _)

theorem eq_reverse {A : Chan} (he : r A = ((a A).val : ℝ)) : A ≤ J (a A) := by
  refine of_maps _ _ _ (opt_realizes A) fun f hf => ?_
  by_contra! hn
  have hg (g : A.X → A.Y) (_ : g ∈ univ) : (opt A).p g * ((a A).val : ℝ) ≤
      (opt A).p g * rank g := by
    rcases ((opt A).nonneg g).eq_or_lt with h|h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (rank_ge (support (opt_realizes A) h)) h.le
  have hs := sum_lt_sum hg ⟨f, mem_univ _, mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hn) hf⟩
  rw [← sum_mul, Law.total, one_mul] at hs
  exact ne_of_lt hs he.symm

end Info.Scale
