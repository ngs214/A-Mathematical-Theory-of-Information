import Information.AggSubseq
import Information.AggKL
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Rank.Sharp
variable {I : Type} [Fintype I] {N : ℕ} {r : ℝ}

theorem law_ext {P Q : Info.Law I} (he : P.p = Q.p) : P = Q := by
  cases P
  cases Q
  cases he
  rfl

def massLaw (a : Law I) : Info.Law I := ⟨a.mass,fun i => (a.pos i).le,a.total⟩

theorem share_aux (hn : 0 < N) (hr : -1 < r) (j : Fin N) :
    share (z hn r) r j = aux hn j := by
  have he (k : Fin N) : (z hn r k) ^ (1/(1+r)) =
      (1 / idx k) / zsum N r ^ (1/(1+r)) := by
    have hx := idx_pos k
    have hp := zsum_pos hn r
    rw [z_scaled,div_rpow (by positivity) hp.le,← rpow_mul hx.le,
      show -(1+r)*(1/(1+r)) = -1 by field_simp [show 1+r ≠ 0 by linarith],
      rpow_neg_one,one_div (idx k)]
  simp only [share,normalize,he,← sum_div,← h_eq,aux]
  exact div_div_div_cancel_right₀ (rpow_pos_of_pos (zsum_pos hn r) _).ne' _ _

theorem mu_product (a : Law I) (hn : 0 < N) (hr : -1 < r) (x : I × Fin N) :
    share (a.pair (z hn r)) r x = (share a r).pair (aux hn) x := by
  change _ = share a r x.1 * aux hn x.2
  rw [← share_aux hn hr]
  simp only [share,normalize,Law.pair,Fintype.sum_prod_type,
    mul_rpow (a.pos _).le ((z hn r).pos _).le,← mul_sum,← sum_mul,div_mul_div_comm]

variable (q : Law I) (hn : 0 < N) (s : Sorted (priority q N))

def mu := massLaw (q.pair (aux hn))

def nu : Law (I × Fin N) where
  mass x := (1 / s.rank x) / h (Fintype.card I * N)
  pos x := by
    haveI := q.nonempty
    exact div_pos (one_div_pos.mpr (s.pos x)) (h_pos (Nat.mul_pos Fintype.card_pos hn))
  total := by
    haveI := q.nonempty
    rw [← sum_div,s.reciprocal,Fintype.card_prod,Fintype.card_fin,
      div_self (h_pos (Nat.mul_pos Fintype.card_pos hn)).ne']

include q hn in
theorem H_pos : 0 < H (Fintype.card I) N := by
  haveI := q.nonempty
  exact div_pos (h_pos (Nat.mul_pos Fintype.card_pos hn)) (h_pos hn)

theorem ratio (x : I × Fin N) :
    fac q s x = H (Fintype.card I) N * nu q hn s x / (mu q hn).p x := by
  haveI := q.nonempty
  have hj := idx_pos x.2
  have hp := q.pos x.1
  have hr := s.pos x
  have hh := h_pos hn
  have hk := h_pos (Nat.mul_pos (Fintype.card_pos (α := I)) hn)
  simp only [fac,H,nu,mu,massLaw,Law.pair,aux]
  field_simp
  ring

theorem defect_ratio (x : I × Fin N) :
    defect q s x = logb 2 (H (Fintype.card I) N * nu q hn s x / (mu q hn).p x) := by
  rw [← ratio];rfl

theorem match_iff :
    (∀ x, fac q s x = H (Fintype.card I) N) ↔ mu q hn = massLaw (nu q hn s) := by
  have hc := H_pos q hn
  constructor
  · intro h
    apply law_ext
    funext x
    have e := h x
    have hp : 0 < (mu q hn).p x := (q.pair (aux hn)).pos _
    rw [ratio q hn,div_eq_iff hp.ne'] at e
    exact (mul_left_cancel₀ hc.ne' e).symm
  intro h x
  rw [ratio q hn,h]
  exact mul_div_cancel_right₀ _ ((nu q hn s).pos x).ne'

theorem mean_log :
    (q.pair (aux hn)).mean (defect q s) =
      logb 2 (H (Fintype.card I) N) - Agg.rel (mu q hn) (massLaw (nu q hn s)) := by
  have hc := H_pos q hn
  have e (x : I × Fin N) : defect q s x =
      logb 2 (H (Fintype.card I) N) - logb 2 ((mu q hn).p x / nu q hn s x) := by
    have hp : 0 < (mu q hn).p x := (q.pair (aux hn)).pos _
    have hv := (nu q hn s).pos x
    rw [defect_ratio q hn,logb_div (mul_pos hc hv).ne' hp.ne',logb_mul hc.ne' hv.ne',
      logb_div hp.ne' hv.ne']
    ring
  rw [funext e,Law.mean_sub,Law.mean_const]
  rfl

end Info.Rank.Sharp
