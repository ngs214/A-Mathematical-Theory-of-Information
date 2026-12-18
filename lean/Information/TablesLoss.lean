import Information.Tables

noncomputable section
open Finset
open scoped Classical
namespace Info.Tables

variable {X U V : Type} [Fintype X] [Fintype U] [Fintype V]

def mass (p : X → ℝ) (K : Channel X U) (u : U) := ∑ x, p x * (K x).p u

def posterior (p : X → ℝ) (K : Channel X U) (u : U) (x : X) :=
  p x * (K x).p u / mass p K u

def score (p : X → ℝ) (K : Channel X U) :=
  ∑ x, ∑ u, mass p K u * (posterior p K u x)^2

def scatter (p : X → ℝ) (K : Channel X U) (W : Channel X V) (D : Channel U V)
    (x : X) (u : U) (v : V) :=
  mass p K u * (D u).p v * (posterior p K u x - posterior p W v x)^2

variable {p : X → ℝ} {K : Channel X U} {W : Channel X V} {D : Channel U V}

theorem mass_ge (hp : ∀ x, 0 ≤ p x) (K : Channel X U) (u : U) (x : X) :
    p x * (K x).p u ≤ mass p K u :=
  single_le_sum (f := fun y => p y * (K y).p u)
    (fun i _ => mul_nonneg (hp i) ((K i).nonneg u)) (mem_univ x)

theorem mass_nn (hp : ∀ x, 0 ≤ p x) (K : Channel X U) (u : U) : 0 ≤ mass p K u :=
  sum_nonneg fun i _ => mul_nonneg (hp i) ((K i).nonneg u)

theorem mass_post (hp : ∀ x, 0 ≤ p x) (K : Channel X U) (u : U) (x : X) :
    mass p K u * posterior p K u x = p x * (K x).p u := by
  by_cases he : mass p K u = 0
  · rw [he,zero_mul]
    exact le_antisymm (mul_nonneg (hp x) ((K x).nonneg u)) ((mass_ge hp K u x).trans_eq he)
  · exact mul_div_cancel₀ _ he

omit [Fintype X] in
theorem joint_transfer (hp : ∀ x, 0 ≤ p x)
    (h : On {x | 0 < p x} K W D) (x : X) (v : V) :
    ∑ u, p x * (K x).p u * (D u).p v = p x * (W x).p v := by
  rcases (hp x).eq_or_lt with he|ht
  · simp [← he]
  · rw [h x ht v,mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem mass_transfer (hp : ∀ x, 0 ≤ p x)
    (h : On {x | 0 < p x} K W D) (v : V) :
    ∑ u, mass p K u * (D u).p v = mass p W v := by
  unfold mass
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => joint_transfer hp h x v

theorem posterior_transfer (hp : ∀ x, 0 ≤ p x)
    (h : On {x | 0 < p x} K W D) (v : V) (x : X) :
    ∑ u, mass p K u * (D u).p v * posterior p K u x =
      mass p W v * posterior p W v x := by
  rw [mass_post hp W,← joint_transfer hp h x]
  exact sum_congr rfl fun u _ => by rw [mul_right_comm,mass_post hp]

theorem loss_row (hp : ∀ x, 0 ≤ p x)
    (h : On {x | 0 < p x} K W D) (x : X) (v : V) :
    ∑ u, scatter p K W D x u v =
      (∑ u, mass p K u * (D u).p v * posterior p K u x ^ 2) -
        mass p W v * posterior p W v x ^ 2 := by
  calc
    _ = ∑ u, (mass p K u * (D u).p v * posterior p K u x ^ 2 -
      mass p K u * (D u).p v * posterior p K u x * (2*posterior p W v x) +
      mass p K u * (D u).p v * posterior p W v x ^ 2) := by
      apply sum_congr rfl
      intro u _
      unfold scatter
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,
        posterior_transfer hp h,mass_transfer hp h]
      ring

theorem posterior_loss (hp : ∀ x, 0 ≤ p x) (h : On {x | 0 < p x} K W D) :
    score p K - score p W = ∑ x, ∑ v, ∑ u, scatter p K W D x u v := by
  rw [score,score,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [loss_row hp h, sum_sub_distrib]
  congr 1
  rw [sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_mul,← mul_sum,(D u).total,mul_one]

theorem scatter_nn (hp : ∀ x, 0 ≤ p x) (K : Channel X U) (W : Channel X V)
    (D : Channel U V) (x : X) (u : U) (v : V) : 0 ≤ scatter p K W D x u v :=
  mul_nonneg (mul_nonneg (mass_nn hp K u) ((D u).nonneg v)) (sq_nonneg _)

theorem score_mono (hp : ∀ x, 0 ≤ p x) (h : Supplies {x | 0 < p x} K W) :
    score p W ≤ score p K := by
  obtain ⟨D,hD⟩ := h
  apply sub_nonneg.mp
  rw [posterior_loss hp hD]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    scatter_nn hp _ _ _ _ _ _

theorem all_zero {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, 0 ≤ f i)
    (he : ∑ i, f i = 0) (i : I) : f i = 0 :=
  le_antisymm ((single_le_sum (f := f) (fun j _ => h j) (mem_univ i)).trans_eq he) (h i)

theorem posterior_equal (hp : ∀ x, 0 ≤ p x) (h : On {x | 0 < p x} K W D)
    (he : score p K = score p W) (x : X) (u : U) (v : V)
    (hm : 0 < mass p K u * (D u).p v) : posterior p K u x = posterior p W v x := by
  have hh := (posterior_loss hp h).symm.trans (sub_eq_zero.mpr he)
  have hx := all_zero (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    scatter_nn hp K W D _ _ _) hh x
  have hv := all_zero (fun _ => sum_nonneg fun _ _ => scatter_nn hp K W D _ _ _) hx v
  have hu := all_zero (fun _ => scatter_nn hp K W D _ _ _) hv u
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hu).resolve_left hm.ne'))

/-- Equality regenerates the original joint law, including the given forward decoder.
A reverse decoder on outputs with zero mass can be chosen freely. -/
theorem reconstruct (hp : ∀ x, 0 ≤ p x) (h : On {x | 0 < p x} K W D)
    (he : score p K = score p W) (fallback : Channel V U) :
    ∃ R : Channel V U, (∀ x, 0 < p x → ∀ u v, (K x).p u * (D u).p v =
        (W x).p v * (R v).p u) ∧
      ∀ v u, (D u).p v = 0 → (fallback v).p u = 0 → (R v).p u = 0 := by
  let R : Channel V U := fun v => if hv : mass p W v = 0 then fallback v else
    ⟨fun u => mass p K u * (D u).p v / mass p W v,
      fun u => div_nonneg (mul_nonneg (mass_nn hp K u) ((D u).nonneg v)) (mass_nn hp W v),
      by rw [← sum_div,mass_transfer hp h,div_self hv]⟩
  refine ⟨R,?_,?_⟩
  · intro x hpx u v
    have hmu : 0 ≤ mass p K u * (D u).p v := mul_nonneg (mass_nn hp K u) ((D u).nonneg v)
    have hm : mass p K u * (D u).p v ≤ mass p W v := by
      rw [← mass_transfer hp h]
      exact single_le_sum (f := fun u => mass p K u * (D u).p v)
        (fun i _ => mul_nonneg (mass_nn hp K i) ((D i).nonneg v)) (mem_univ u)
    have e : mass p K u * (D u).p v * posterior p K u x =
        mass p K u * (D u).p v * posterior p W v x := by
      rcases hmu.eq_or_lt with e|e
      · rw [← e,zero_mul,zero_mul]
      · rw [posterior_equal hp h he x u v e]
    have m : mass p W v * (R v).p u = mass p K u * (D u).p v := by
      by_cases hz : mass p W v = 0
      · rw [hz,zero_mul]
        exact le_antisymm hmu (hm.trans_eq hz)
      · simp only [R,dif_neg hz]
        exact mul_div_cancel₀ _ hz
    apply mul_left_cancel₀ hpx.ne'
    rw [← mul_assoc,← mass_post hp K,mul_right_comm,e,← m,mul_right_comm,
      mass_post hp W,mul_assoc]
  · intro v u hu hf
    unfold R
    split
    · exact hf
    · simp [hu]
end Info.Tables
