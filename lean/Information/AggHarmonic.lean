import Information.AggShares
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Rank.Sharp
variable {I J : Type} [Fintype I] [Fintype J] {N : ℕ} {r : ℝ}

theorem mult_V (a : Law I) (b : Law J) (r : ℝ) :
    V (a.pair b) r = V a r * V b r := by
  rw [V,V,V,← mul_rpow (psum_pos a r).le (psum_pos b r).le]
  simp only [psum,Law.pair,Fintype.sum_prod_type,
    mul_rpow (a.pos _).le (b.pos _).le,← mul_sum,← sum_mul]

theorem z_defect (a : Law I) (hn : 0 < N) (s : Sorted (priority a N)) (r : ℝ) :
    (a.pair (aux hn)).mean (fun x => (fac a s x)^(-r)) =
      H (Fintype.card I) N ^ (-r) * Agg.zFinite (mu a hn) (massLaw (nu a hn s)) (1+r) := by
  rw [Agg.zFinite,mul_sum,Law.mean]
  apply sum_congr rfl
  intro x _
  have hc := H_pos a hn
  have hp : 0 < (mu a hn).p x := (a.pair (aux hn)).pos _
  have hv := (nu a hn s).pos x
  change (mu a hn).p x * (fac a s x)^(-r) =
    H (Fintype.card I) N ^ (-r) * ((mu a hn).p x ^ (1+r) * nu a hn s x ^ (1-(1+r)))
  rw [ratio a hn,div_rpow (mul_pos hc hv).le hp.le,mul_rpow hc.le hv.le,
    rpow_add hp,rpow_one,show 1-(1+r) = -r by ring,rpow_neg hp.le,div_inv_eq_mul]
  ring

theorem shortfall_power (a : Law I) (hn : 0 < N) (hr : -1 < r)
    (s : Sorted (priority (share a r) N)) :
    moment (a.pair (z hn r)) s.rank r / moment (z hn r) idx r =
      V a r * H (Fintype.card I) N ^ (-r) *
        Agg.zFinite (mu (share a r) hn) (massLaw (nu (share a r) hn s)) (1+r) := by
  rw [moment_ratio a hn hr s,z_defect,mul_assoc]

theorem match_defect (q : Law I) (hn : 0 < N) (s : Sorted (priority q N)) :
    (∃ c : ℝ, ∀ x, defect q s x = c) ↔ mu q hn = massLaw (nu q hn s) := by
  rw [← match_iff]
  constructor
  · rintro ⟨c,hc⟩
    have k (x) : fac q s x = (2:ℝ)^c := by
      rw [← hc x]
      exact (rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) (one_pos.trans_le (fac_one q s x))).symm
    have e := fac_mean q hn s
    rw [funext k,Law.mean_const] at e
    exact fun x => (k x).trans e
  intro h
  exact ⟨logb 2 (H (Fintype.card I) N),fun x => congrArg (logb 2) (h x)⟩

theorem singleton (u : Trial 1 N) (z : u.Ω × Fin N) : D u.s z = 0 ∧ D u.t z = 0 := by
  have hn : 0 < N := z.2.pos
  have e : H 1 N = 1 := by rw [H,one_mul,div_self (h_pos hn).ne']
  have aux0 {Y : Type} {A : u.Ω → Y} (s : Orders u.p u.x A N) : D s z = 0 := by
    have hb := D_bound hn s fun y => (row_size u.x A y).trans u.support
    have hp (k : u.Ω × Fin N) : 1 ≤ (2:ℝ)^D s k := one_le_rpow (by norm_num) (D_nonneg _ _)
    have he := (u.p.pair (aux hn)).mean_mono hp
    have h : (u.p.pair (aux hn)).mean (fun _ => (1:ℝ)) =
        (u.p.pair (aux hn)).mean (fun k => (2:ℝ)^D s k) :=
      le_antisymm he (hb.trans_eq (e.trans ((u.p.pair (aux hn)).mean_const _).symm))
    have k := ((u.p.pair (aux hn)).mean_eq_iff hp).mp h z
    exact ((D_nonneg s z).eq_or_lt.resolve_right
      (fun h => (one_lt_rpow (by norm_num : (1:ℝ)<2) h).ne k)).symm
  exact ⟨aux0 u.s,aux0 u.t⟩

end Info.Rank.Sharp
