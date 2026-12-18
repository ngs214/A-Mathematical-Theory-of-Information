import Information.AggFinest
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Rank

variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y] {r : ℝ} {N M d : ℕ}

theorem mean_right (a : Law I) (f : I → ℝ) (c : ℝ) :
    a.mean (fun i => f i * c) = a.mean f * c := by
  simp only [Law.mean,sum_mul,mul_assoc]

theorem schedule_factor (a q : Law I) (b : Law J)
    (s : Sorted (priority q (Fintype.card J))) (r : ℝ) :
    let rank := fun x : I × J => s.rank (x.1,(sort b.mass).ord x.2)
    r * moment (a.pair b) (G (a.pair b)) r ≤ r * moment (a.pair b) rank r ∧
    r * moment (a.pair b) rank r ≤
      r * (moment b (G b) r * ∑ i, a i * (q i)^(-r)) := by
  let e := Equiv.prodCongr (Equiv.refl I) (sort b.mass).ord
  refine ⟨moment_min _ (relabel e s.ord) _,?_⟩
  have h := (a.pair b).mean_mono (fun x =>
    signed_pow_mono r _ _ (s.pos (e x)) (schedule q s (e x)))
  rw [Law.mean_smul,Law.mean_smul] at h
  apply h.trans_eq
  congr 1
  change (a.pair b).mean (fun x => (G b x.2 / q x.1)^r) = _
  rw [Law.pair_mean]
  have k (i : I) : b.mean (fun j => (G b j / q i)^r) =
      moment b (G b) r * q i ^ (-r) := by
    simp_rw [fun j => div_rpow ((sort b.mass).pos j).le (q.pos i).le (z:=r)]
    rw [Law.mean_div,rpow_neg (q.pos i).le,div_eq_mul_inv]
    rfl
  simp only [k,Law.mean_smul]
  rfl

theorem schedule_entropy (a : Law I) (b : Law J)
    (s : Sorted (priority a (Fintype.card J))) :
    let rank := fun x : I × J => s.rank (x.1,(sort b.mass).ord x.2)
    (a.pair b).mean (fun x => logb 2 (rank x)) - b.mean (fun j => logb 2 (G b j)) ≤
      a.mean (fun i => -logb 2 (a i)) := by
  let e := Equiv.prodCongr (Equiv.refl I) (sort b.mass).ord
  have h := (a.pair b).mean_mono (fun x =>
    log_mono _ _ (s.pos (e x)) (schedule a s (e x)))
  apply sub_le_iff_le_add.mpr
  apply h.trans_eq
  change (a.pair b).mean (fun x => logb 2 (G b x.2 / a x.1)) = _
  rw [Law.pair_mean]
  have k (i : I) : b.mean (fun j => logb 2 (G b j / a i)) =
      -logb 2 (a i) + b.mean (fun j => logb 2 (G b j)) := by
    simp_rw [fun j => logb_div (b:=2) ((sort b.mass).pos j).ne' (a.pos i).ne']
    rw [Law.mean_sub,Law.mean_const]
    ring
  simp only [k,Law.mean_add,Law.mean_const]

variable {F : Y → Type} [∀ y, Fintype (F y)] (P : Law Y) (A : ∀ y, Law (F y))

def costOf (R : ∀ y, F y → ℝ) (r : ℝ) :=
  if r = 0 then P.mean (fun y => (A y).mean (fun i => logb 2 (R y i)))
  else logb 2 (P.mean (fun y => moment (A y) (R y) r)) / r

def productCost (b : Law J) (r : ℝ) :=
  costOf P (fun y => (A y).pair b) (fun y x => G (A y) x.1 * G b x.2) r

theorem product_cost (b : Law J) (r : ℝ) :
    productCost P A b r = condCost P A r + C b r ∧
    productCost P A b r ≤ condCost P (fun y => (A y).pair b) r := by
  suffices e : productCost P A b r = condCost P A r + C b r from
    ⟨e,e.le.trans (le_sub_iff_add_le.mp (min_increment P A b r))⟩
  unfold productCost costOf condCost C
  by_cases hr : r = 0
  · simp only [hr,if_true,Law.pair_mean,
      fun y i j => logb_mul (b:=2) ((sort (A y).mass).pos i).ne' ((sort b.mass).pos j).ne',
      Law.mean_add,Law.mean_const]
  simp only [if_neg hr]
  have e (y : Y) : moment ((A y).pair b) (fun x => G (A y) x.1 * G b x.2) r =
      moment (A y) (G (A y)) r * moment b (G b) r := by
    unfold moment
    rw [Law.pair_mean]
    simp only [fun i j => mul_rpow ((sort (A y).mass).pos i).le ((sort b.mass).pos j).le (z:=r),
      Law.mean_smul,mean_right]
  simp only [e,mean_right]
  rw [logb_mul (P.mean_pos fun y => moment_pos (A y) r).ne' (moment_pos b r).ne',add_div]

end Info.Rank
