import Information.RankLog

/-! L3. The power-biased auxiliary, its genuine decreasing-probability ranks,
    and the ratio of moments reduced to one expectation. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I J : Type} [Fintype I] [Fintype J] {N d : ℕ} {r : ℝ}

lemma Law.nonempty (p : Law I) : Nonempty I := by
  by_contra h
  letI : IsEmpty I := ⟨fun x => h ⟨x⟩⟩
  simpa using p.total

lemma Law.mean_pos (p : Law I) {f : I → ℝ} (hf : ∀ i, 0 < f i) :
    0 < p.mean f := by
  letI := p.nonempty
  exact sum_pos (fun i _ => mul_pos (p.pos i) (hf i)) univ_nonempty

lemma Law.mean_div (p : Law I) (f : I → ℝ) (c : ℝ) :
    p.mean (fun i => f i / c) = p.mean f / c := by
  simp only [Law.mean, sum_div, mul_div_assoc]

def normalize (f : I → ℝ) (hf : ∀ i, 0 < f i) (hi : Nonempty I) : Law I where
  mass i := f i / ∑ j, f j
  pos i := div_pos (hf _) (sum_pos (fun i _ => hf i) univ_nonempty)
  total := by rw [← sum_div, div_self (sum_pos (fun i _ => hf i) univ_nonempty).ne']

def psum (a : Law I) (r : ℝ) := ∑ i, a i ^ (1 / (1 + r))
def V (a : Law I) (r : ℝ) := psum a r ^ (1 + r)
def share (a : Law I) (r : ℝ) :=
  normalize (fun i => a i ^ (1 / (1 + r))) (fun i => rpow_pos_of_pos (a.pos i) _) a.nonempty

lemma psum_pos (a : Law I) (r : ℝ) : 0 < psum a r := by
  letI := a.nonempty
  exact sum_pos (fun i _ => rpow_pos_of_pos (a.pos i) _) univ_nonempty

lemma V_pos (a : Law I) (r : ℝ) : 0 < V a r := rpow_pos_of_pos (psum_pos a r) _

lemma share_scale (a : Law I) (hr : -1 < r) (i : I) :
    a i = V a r * (share a r i) ^ (1+r) := by
  change a i = psum a r ^ (1+r) * ((a i ^ (1 / (1+r))) / psum a r) ^ (1+r)
  have hp := a.pos i
  have hs := psum_pos a r
  rw [div_rpow (by positivity) hs.le, ← rpow_mul hp.le, one_div, inv_mul_cancel₀
      (show 1+r ≠ 0 by linarith), rpow_one, mul_div_cancel₀ _ (by positivity)]

def zsum (N : ℕ) (r : ℝ) := ∑ j : Fin N, (idx j) ^ (-(1+r))
def z (hn : 0 < N) (r : ℝ) :=
  normalize (fun j : Fin N => (idx j) ^ (-(1+r)))
    (fun j => rpow_pos_of_pos (idx_pos j) _) ⟨⟨0,hn⟩⟩

lemma zsum_pos (hn : 0 < N) (r : ℝ) : 0 < zsum N r :=
  sum_pos (fun j _ => rpow_pos_of_pos (idx_pos j) _) ⟨⟨0,hn⟩, mem_univ _⟩

lemma z_scaled (hn : 0 < N) (r : ℝ) (j : Fin N) :
    z hn r j = (idx j)^(-(1+r)) / zsum N r := rfl

lemma scale_priority (a : Law I) (hn : 0 < N) (hr : -1 < r) (x : I × Fin N) :
    a.pair (z hn r) x = (V a r / zsum N r) * priority (share a r) N x ^ (1+r) := by
  have hp := (share a r).pos x.1
  have hj := idx_pos x.2
  rw [priority, div_rpow hp.le hj.le]
  change a x.1 * z hn r x.2 = _
  rw [share_scale a hr, z_scaled, rpow_neg hj.le]
  ring

lemma power_priority_iff (a : Law I) (hn : 0 < N) (hr : -1 < r) (x y : I × Fin N) :
    priority (share a r) N x ≤ priority (share a r) N y ↔
      (a.pair (z hn r)) x ≤ (a.pair (z hn r)) y := by
  rw [scale_priority a hn hr x, scale_priority a hn hr y, mul_le_mul_iff_of_pos_left
    (div_pos (V_pos a r) (zsum_pos hn r)), priority, priority, rpow_le_rpow_iff
      (div_pos ((share a r).pos x.1) (idx_pos x.2)).le (div_pos ((share a r).pos y.1) (idx_pos y.2)).le
      (by linarith : 0 < 1+r)]

def moment (a : Law I) (R : I → ℝ) (r : ℝ) := a.mean (fun i => (R i)^r)
lemma z_moment (hn : 0 < N) (r : ℝ) :
    moment (z hn r) idx r = h N / zsum N r := by
  rw [h_eq, sum_div, moment, Law.mean]
  refine sum_congr rfl fun j _ => ?_
  rw [z_scaled, div_mul_eq_mul_div, ← rpow_add (idx_pos j), show -(1+r)+r = -1 by ring,
    rpow_neg_one, one_div]

def fac (q : Law I) (s : Sorted (priority q N)) (x : I × Fin N) :=
  idx x.2 / q x.1 / s.rank x

lemma fac_one (q : Law I) (s : Sorted (priority q N)) (x : I × Fin N) :
    1 ≤ fac q s x := (one_le_div (s.pos x)).mpr (schedule q s x)

lemma fac_mean (q : Law I) (hn : 0 < N) (s : Sorted (priority q N)) :
    (q.pair (aux hn)).mean (fac q s) = h (Fintype.card I * N) / h N := by
  refine Eq.trans ?_ (defect_moment q hn s)
  apply congrArg (q.pair (aux hn)).mean
  funext x
  exact (rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num)
    (zero_lt_one.trans_le (fac_one q s x))).symm

lemma moment_ratio (a : Law I) (hn : 0 < N) (hr : -1 < r)
    (s : Sorted (priority (share a r) N)) :
    moment (a.pair (z hn r)) s.rank r / moment (z hn r) idx r =
      V a r * ((share a r).pair (aux hn)).mean (fun x => (fac (share a r) s x)^(-r)) := by
  rw [z_moment, moment, Law.mean, sum_div, Law.mean, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hp := (share a r).pos x.1
  have hj := idx_pos x.2
  have hs := s.pos x
  have hz := zsum_pos hn r
  have hh := h_pos hn
  rw [scale_priority a hn hr, priority, fac, div_rpow (div_pos hj hp).le hs.le,
    div_rpow hj.le hp.le, rpow_add (div_pos hp hj), rpow_one, div_rpow hp.le hj.le,
    rpow_neg hj.le, rpow_neg hp.le, rpow_neg hs.le]
  change _ = V a r * ((share a r x.1 * ((1 / idx x.2) / h N)) * _)
  field_simp
  ring

end Info.Rank
