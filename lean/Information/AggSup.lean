import Information.AggHeavy
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Rank.Sharp

variable {N d : ℕ} {ε : ℝ}

theorem both_exact {a b c : ℝ} (hc : 0 < c) (e : min ((2:ℝ)^a) ((2:ℝ)^b) = 1 / c) :
    both (b-a) = c * ((2:ℝ)^a + (2:ℝ)^b) - 2 := by
  unfold both
  rcases le_total a b with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),rpow_sub (by norm_num)]
    rw [min_eq_left (rpow_le_rpow_of_exponent_le (by norm_num) h)] at e
    rw [e]
    field_simp
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,rpow_sub (by norm_num)]
    rw [min_eq_right (rpow_le_rpow_of_exponent_le (by norm_num) h)] at e
    rw [e]
    field_simp
    ring

def near (hd : 2 ≤ d) (he : 0 < ε) (hl : 2*ε < 1) (N : ℕ) : Trial d N where
  Ω := Samples d
  X := Fin d
  Y := Fin d
  Z := Fin d
  p := paired hd he hl
  x := state
  A := see true
  B := see false
  support := ((card_onto state (fun i => ⟨(true,i,i),rfl⟩)).trans (Fintype.card_fin d)).le
  s := orders _ _ _ _
  t := orders _ _ _ _

theorem near_exact (hd : 2 ≤ d) (he : 0 < ε) (hl : 2*ε < 1) (hn : 0 < N)
    (hs : ε*((d:ℝ)*N) < (1-ε)*(d-1:ℝ)) :
    (near hd he hl N).measure hn both = 2*((1-ε)*H d N - 1) := by
  let s := orders (paired hd he hl) state (see true) N
  let t := orders (paired hd he hl) state (see false) N
  let q := (paired hd he hl).pair (aux hn)
  have e : (near hd he hl N).measure hn both =
      q.mean (fun z => (1-ε)*((2:ℝ)^D s z + (2:ℝ)^D t z) - 2) := by
    apply congrArg q.mean
    funext z
    change both (err s t z) = _
    rw [err_eq]
    exact both_exact (by linarith) (heavy_min s t z hs)
  rw [e,Law.mean_sub,Law.mean_const,Law.mean_smul,Law.mean_add]
  unfold q
  rw [full_D s hn (dim_see true),full_D t hn (dim_see false)]
  ring

theorem near_lower (hd : 2 ≤ d) (hn : 0 < N) {r : ℝ} (hr : r < 2*(H d N-1)) :
    ∃ u : Trial d N, r < u.measure hn both := by
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 2*ε < 1 ∧ ε*((d:ℝ)*N) < (1-ε)*(d-1:ℝ) ∧
      r < 2*((1-ε)*H d N-1) := by
    have hp := dreal hd
    have h₁ : Continuous (fun ε : ℝ => 2*ε) := by fun_prop
    have h₂ : Continuous (fun ε : ℝ => (1-ε)*(d-1:ℝ)-ε*((d:ℝ)*N)) := by fun_prop
    have h₃ : Continuous (fun ε : ℝ => 2*((1-ε)*H d N-1)) := by fun_prop
    have k := h₁.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
    have l := h₂.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
    have m := h₃.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
    simp only [mul_zero,zero_mul,sub_zero,one_mul] at k l m
    filter_upwards [k.eventually (gt_mem_nhds one_pos),l.eventually (lt_mem_nhds (sub_pos.mpr hp)),
      m.eventually (lt_mem_nhds hr)] with z hz hz' hz''
    exact ⟨hz,sub_pos.mp hz',hz''⟩
  have ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,h1,h2,h3⟩ := (ht.and he).exists
  exact ⟨near hd hε h1 N,by rw [near_exact hd hε h1 hn h2]; exact h3⟩

theorem both_sharp (hd : 0 < d) (hn : 0 < N) :
    IsLUB (Set.range (fun u : Trial d N => u.measure hn both)) (2*(H d N-1)) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨u,rfl⟩
    exact u.both_bound hn
  · intro r hr
    rcases Nat.eq_or_lt_of_le hd with h1|h2
    · subst d
      have e := (half_sharp (d := 1) one_pos hn).1.1
      obtain ⟨u,_⟩ := e
      have h' : 0 ≤ u.measure hn both := Law.mean_nonneg _ (fun _ =>
        sub_nonneg.mpr (one_le_rpow (by norm_num) (abs_nonneg _)))
      change 2*(H 1 N-1) ≤ r
      simp only [H,one_mul,div_self (h_pos hn).ne',sub_self,mul_zero]
      exact h'.trans (hr ⟨u,rfl⟩)
    apply le_of_not_gt
    intro he
    obtain ⟨u,hu⟩ := near_lower h2 hn he
    exact hu.not_le (hr ⟨u,rfl⟩)

end Info.Rank.Sharp
