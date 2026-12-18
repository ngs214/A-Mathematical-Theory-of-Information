import Information.RankAll

/-! Lower end of the finite-auxiliary range. The product law is sorted
    with ties favoring coordinatewise predecessors. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y] {r : ℝ} {N d : ℕ}

def orderedKey (a : Law I) (b : Law J) (x : I × J) : ℝ ×ₗ ℝ :=
  toLex (-(a.pair b x), G a x.1 + G b x.2)

lemma key_order (a : Law I) (b : Law J) :
    ∃ s : Sorted (a.pair b).mass, ∀ x y, s.ord x ≤ s.ord y →
      orderedKey a b x ≤ orderedKey a b y := by
  let e := Fintype.equivFin (I × J)
  let f := fun k => orderedKey a b (e.symm k)
  let σ := Tuple.sort f
  let o := e.trans σ.symm
  have h (x y : I × J) (hxy : o x ≤ o y) : orderedKey a b x ≤ orderedKey a b y := by
    have g : σ.symm (e x) ≤ σ.symm (e y) := hxy
    have hh : f (σ (σ.symm (e x))) ≤ f (σ (σ.symm (e y))) := Tuple.monotone_sort f g
    simpa [f] using hh
  exact ⟨⟨o,fun {x y} hxy => neg_le_neg_iff.mp (Prod.Lex.monotone_fst _ _ (h x y hxy))⟩, h⟩

lemma idx_strict : StrictMono (idx (N:=N)) := by
  intro i j h
  unfold idx
  exact_mod_cast Nat.add_lt_add_right h 1

lemma key_rect (a : Law I) (b : Law J) {s : Sorted (a.pair b).mass}
    (hs : ∀ x y, s.ord x ≤ s.ord y → orderedKey a b x ≤ orderedKey a b y)
    (x y : I × J) (hx : (sort a.mass).ord x.1 ≤ (sort a.mass).ord y.1)
    (hy : (sort b.mass).ord x.2 ≤ (sort b.mass).ord y.2) :
    s.ord x ≤ s.ord y := by
  by_contra! h
  have he : (a.pair b) y ≤ (a.pair b) x := mul_le_mul ((sort a.mass).sorted hx)
    ((sort b.mass).sorted hy) (b.pos _).le (a.pos _).le
  have ht := (Prod.Lex.le_iff.mp (hs y x h.le))
  change -(a.pair b y) < -(a.pair b x) ∨ _ ∧
    G a y.1 + G b y.2 ≤ G a x.1 + G b x.2 at ht
  have hv := (ht.resolve_left (not_lt.mpr (neg_le_neg he))).2
  rcases hx.eq_or_lt with h1|h1
  · rcases hy.eq_or_lt with h2|h2
    · exact h.ne' (congrArg s.ord (Prod.ext ((sort _).ord.injective h1) ((sort _).ord.injective h2)))
    · exact hv.not_lt (add_lt_add_of_le_of_lt (idx_mono hx) (idx_strict h2))
  · exact hv.not_lt (add_lt_add_of_lt_of_le (idx_strict h1) (idx_mono hy))

theorem rank_rectangle (a : Law I) (b : Law J) :
    ∃ s : Sorted (a.pair b).mass, ∀ x : I × J, G a x.1 * G b x.2 ≤ s.rank x := by
  obtain ⟨s,hs⟩ := key_order a b
  refine ⟨s,fun x => ?_⟩
  rw [G,G, Sorted.count, Sorted.count, s.count, Fintype.sum_prod_type, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h3 <;> norm_num
  exact (h3 (key_rect a b hs (i,j) x h1 h2)).elim

lemma min_schedule (a : Law I) (b : Law J) (f : ℝ → ℝ)
    (hf : ∀ u v, 0 < u → u ≤ v → f u ≤ f v) :
    (a.pair b).mean (fun x => f (G a x.1 * G b x.2)) ≤
      (a.pair b).mean (fun x => f (G (a.pair b) x)) := by
  obtain ⟨s,hs⟩ := rank_rectangle a b
  rw [← rank_eq _ s _ hf]
  exact Law.mean_mono _ fun x => hf _ _ (mul_pos (Sorted.pos _ _) (Sorted.pos _ _)) (hs x)

lemma min_power (a : Law I) (b : Law J) (r : ℝ) :
    r * moment a (G a) r ≤ r * (moment (a.pair b) (G (a.pair b)) r / moment b (G b) r) := by
  have h := min_schedule a b _ (signed_pow_mono r)
  rw [Law.mean_smul, Law.mean_smul, Law.pair_mean] at h
  rw [← mul_div_assoc, le_div_iff₀ (moment_pos _ _), mul_assoc]
  have he (i : I) : b.mean (fun j => (G a i * G b j)^r) = (G a i)^r * moment b (G b) r := by
    simp_rw [fun j => mul_rpow ((sort a.mass).pos i).le ((sort b.mass).pos j).le (z:=r)]
    exact Law.mean_smul _ _ _
  have h' : a.mean (fun i => b.mean (fun j => (G a i * G b j)^r)) =
      moment a (G a) r * moment b (G b) r := by
    simp_rw [he]
    unfold moment Law.mean
    rw [sum_mul]
    exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  rw [h'] at h
  exact h

lemma min_log (a : Law I) (b : Law J) :
    a.mean (fun i => logb 2 (G a i)) ≤ (a.pair b).mean (fun x => logb 2 (G (a.pair b) x)) -
      b.mean (fun j => logb 2 (G b j)) := by
  have h := min_schedule a b _ log_mono
  rw [Law.pair_mean] at h
  simp_rw [fun i j => logb_mul (b:=2) ((sort a.mass).pos i).ne' ((sort b.mass).pos j).ne', Law.mean_add, Law.mean_const] at h
  rw [le_sub_iff_add_le]
  exact h

variable {F : Y → Type} [∀ y, Fintype (F y)] (P : Law Y) (A : ∀ y, Law (F y))

theorem min_increment (b : Law J) (r : ℝ) : condCost P A r ≤ increment P A b r := by
  by_cases h : r = 0
  · subst r
    have hm := P.mean_mono (fun y => min_log (A y) b)
    rw [Law.mean_sub, Law.mean_const] at hm
    simpa [increment, C, condCost] using hm
  rw [increment_nonzero P A b h, condCost, if_neg h]
  have hm := P.mean_mono (fun y => min_power (A y) b r)
  rw [Law.mean_smul, Law.mean_smul] at hm
  exact signed_log_le h (P.mean_pos (fun y => moment_pos (A y) r)) (ratio_pos _ _ _ _) hm

theorem increments_min (r : ℝ) : IsLeast (increments P A r) (condCost P A r) := by
  refine ⟨⟨Fin 1, inferInstance, z Nat.zero_lt_one r,
    (increment_single _ _ _ _).symm⟩, ?_⟩
  rintro _ ⟨J,fJ,b,rfl⟩
  exact min_increment P A b r

theorem increments_zero (r : ℝ) (hd : ∀ y, Fintype.card (F y) ≤ 1) :
    increments P A r = {0} := by
  have h (J : Type) [Fintype J] (b : Law J) (f : ℝ → ℝ)
      (hf : ∀ u v, 0 < u → u ≤ v → f u ≤ f v) (y : Y) :
      ((A y).pair b).mean (fun i => f (G ((A y).pair b) i)) = b.mean (fun i => f (G b i)) := by
    letI := Fintype.card_le_one_iff_subsingleton.mp (hd y)
    obtain ⟨j⟩ := (A y).nonempty
    let e : F y × J ≃ J := ⟨Prod.snd,fun i => (j,i),fun i => Prod.ext (Subsingleton.elim _ _) rfl,
      fun _ => rfl⟩
    exact rank_transport _ _ e (by intro i; simp [Law.pair,single_mass,e]) f hf
  have he (J : Type) [Fintype J] (b : Law J) : increment P A b r = 0 := by
    unfold increment condCost C
    split
    · simp_rw [h J b _ log_mono]
      rw [Law.mean_const, sub_self]
    · rename_i hne
      have hw (y : Y) : moment ((A y).pair b) (G ((A y).pair b)) r = moment b (G b) r := by
        have hw := h J b _ (signed_pow_mono r) y
        rw [Law.mean_smul, Law.mean_smul] at hw
        exact mul_left_cancel₀ hne hw
      simp_rw [hw]
      rw [Law.mean_const, sub_self]
  ext v
  constructor
  · rintro ⟨J,fJ,b,rfl⟩
    exact he J b
  · rintro (rfl : v = 0)
    exact ⟨Fin 1, inferInstance, z Nat.zero_lt_one r, (he _ _).symm⟩

end Info.Rank
