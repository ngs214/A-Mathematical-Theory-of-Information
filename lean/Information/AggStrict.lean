import Information.AggMinimal
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Rank.Sharp

variable {N d : ℕ} {Ω X Y Z : Type} [Fintype Ω] {p : Law Ω}
variable {x : Ω → X} {A : Ω → Y} {B : Ω → Z}

theorem full_of_eq (hn : 0 < N) (s : Orders p x A N) (hs : SupportLe x A d)
    (e : (p.pair (aux hn)).mean (fun z => (2:ℝ)^D s z) = H d N) :
    ∀ y, width x A y = d := by
  have hb (y) : h (width x A y * N) / h N ≤ H d N :=
    div_le_div_of_nonneg_right (h_mono (Nat.mul_le_mul_right N (hs y))) (h_pos hn).le
  rw [D_moment] at e
  intro y
  have k := ((obs p x A).mean_eq_iff hb).mp (e.trans ((obs p x A).mean_const _).symm) y
  exact Nat.eq_of_mul_eq_mul_right hn (h_strict.injective
    ((div_left_inj' (h_pos hn).ne').mp k))

theorem strict_common {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    both (a-b) < (2:ℝ)^a + (2:ℝ)^b - 2 := by
  unfold both
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    linarith [one_lt_rpow (by norm_num : (1:ℝ)<2) ha,
      rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (sub_le_self b ha.le)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [one_lt_rpow (by norm_num : (1:ℝ)<2) hb,
      rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (sub_le_self a hb.le)]

theorem extremal (hn : 0 < N) (s : Orders p x A N) (t : Orders p x B N)
    (hs : SupportLe x A d) (ht : SupportLe x B d)
    (e : (p.pair (aux hn)).mean (fun z => both (err s t z)) = 2*(H d N-1)) :
    (∀ y, width x A y = d) ∧ (∀ y, width x B y = d) ∧
    (∀ z, D s z = 0 ∨ D t z = 0) := by
  let q := p.pair (aux hn)
  have hb (z) : both (err s t z) ≤ (2:ℝ)^D t z + (2:ℝ)^D s z - 2 := by
    rw [err_eq]
    exact abs_excess (D_nonneg _ _) (D_nonneg _ _)
  have k := q.mean_mono hb
  rw [Law.mean_sub,Law.mean_const,Law.mean_add] at k
  have h1 : q.mean (fun z => (2:ℝ)^D s z) ≤ H d N := D_bound hn s hs
  have h2 : q.mean (fun z => (2:ℝ)^D t z) ≤ H d N := D_bound hn t ht
  change q.mean _ = _ at e
  rw [e] at k
  have h3 : q.mean (fun z => (2:ℝ)^D s z) = H d N := by linarith
  have h4 : q.mean (fun z => (2:ℝ)^D t z) = H d N := by linarith
  refine ⟨full_of_eq hn s hs h3,full_of_eq hn t ht h4,fun z => ?_⟩
  have he := (q.mean_eq_iff hb).mp (by
    rw [e,Law.mean_sub,Law.mean_const,Law.mean_add,h3,h4]
    ring) z
  rw [err_eq] at he
  rcases (D_nonneg s z).eq_or_lt with h|h
  · exact Or.inl h.symm
  rcases (D_nonneg t z).eq_or_lt with l|l
  · exact Or.inr l.symm
  exact ((strict_common l h).ne he).elim

theorem no_attainment (hd : 3 ≤ d) (hn : 0 < N) (u : Trial d N) :
    u.measure hn both < 2*(H d N-1) := by
  apply (u.both_bound hn).lt_of_ne
  intro e
  obtain ⟨ha,hb,he⟩ := extremal hn u.s u.t (fun y => (row_size _ _ y).trans u.support)
    (fun y => (row_size _ _ y).trans u.support) e
  have h (z : u.Ω) : 1 ≤ hit (D u.s (z,first hn)) + hit (D u.t (z,first hn)) := by
    rcases he (z,first hn) with k|k <;> simp only [hit,k,if_true] <;> split <;> norm_num
  have k := u.p.mean_mono h
  rw [Law.mean_const,Law.mean_add] at k
  have l := k.trans (add_le_add (first_prob u.s hn ha) (first_prob u.t hn hb))
  have hv : (3:ℝ) ≤ d := by exact_mod_cast hd
  rw [← add_div,le_div_iff₀ (by linarith : (0:ℝ)<d)] at l
  linarith

end Info.Rank.Sharp
