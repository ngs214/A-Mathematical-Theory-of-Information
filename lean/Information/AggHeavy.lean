import Information.AggKernel
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Rank.Sharp

variable {N d : ℕ} {ε : ℝ}
variable {Ω X Y : Type} [Fintype Ω] {p : Law Ω} {x : Ω → X} {A : Ω → Y}

theorem D_power (s : Orders p x A N) (z : Ω × Fin N) :
    (2:ℝ)^D s z = idx z.2 / prob p x A z.1 / R s z := by
  change (2:ℝ) ^ logb 2 (idx z.2 / prob p x A z.1 / R s z) = _
  exact rpow_logb (by norm_num) (by norm_num)
    (div_pos (div_pos (idx_pos _) (prob_pos _ _ _ _)) (R_pos _ _))

theorem R_cap (s : Orders p x A N) (z : Ω × Fin N) (hd : SupportLe x A d) :
    R s z ≤ (d:ℝ)*N := by
  let i := tag x A z.1
  let k := (s i.1).ord (i.2,z.2)
  have he : k.val + 1 ≤ d * N := by
    apply le_trans k.isLt
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right N (hd _)
  change (k.val:ℝ)+1 ≤ _
  exact_mod_cast he

theorem R_exact (s : Orders p x A N) (z : Ω × Fin N)
    (he : (N:ℝ)*(1-prob p x A z.1) < prob p x A z.1) : R s z = idx z.2 := by
  let i := tag x A z.1
  have hu : R s z ≤ idx z.2 / prob p x A z.1 :=
    schedule _ (s i.1) (i.2,z.2)
  have hl : idx z.2 ≤ R s z := schedule_lower _ (s i.1) (i.2,z.2)
  have hp := prob_pos p x A z.1
  have he' : idx z.2 * (1-prob p x A z.1) < prob p x A z.1 := by
    rcases le_total (1-prob p x A z.1) 0 with h|h
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (idx_pos _).le h) hp
    · have k : idx z.2 ≤ N := by unfold idx; exact_mod_cast z.2.isLt
      exact (mul_le_mul_of_nonneg_right k h).trans_lt he
  have hu' : R s z < idx z.2 + 1 :=
    hu.trans_lt ((div_lt_iff₀ hp).mpr (by linarith))
  let k := (s i.1).ord (i.2,z.2)
  have e : k.val + 1 < z.2.val + 1 + 1 := by
    change (k.val:ℝ)+1 < (z.2.val:ℝ)+1+1 at hu'
    exact_mod_cast hu'
  apply le_antisymm _ hl
  change (k.val:ℝ)+1 ≤ (z.2.val:ℝ)+1
  exact_mod_cast (Nat.le_of_lt_succ e)

def width (x : Ω → X) (A : Ω → Y) (y : Values A) := Fintype.card (Row x A y)

theorem dim_see (b : Bool) (y : Values (see (d := d) b)) :
    width state (see b) y = d := by
  exact (row_onto state (see b) y (fun i => reach b i _)).trans (Fintype.card_fin _)

variable {hd : 2 ≤ d} {he : 0 < ε} {hl : 2*ε < 1} {b : Bool}

theorem D_heavy (s : Orders (paired hd he hl) state (see b) N) (z : Samples d × Fin N)
    (hs : ε*((d:ℝ)*N) < (1-ε)*(d-1:ℝ)) (hz : see b z.1 = state z.1) :
    (2:ℝ)^D s z = 1 / (1-ε) := by
  have hε : 0 < 1-ε := by linarith
  have hh : prob (paired hd he hl) state (see b) z.1 = 1-ε := by
    rw [given,kernel,if_pos hz]
  have k : (N:ℝ)*ε < 1-ε := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ d by positivity)
    linarith
  have hu := R_exact s z (by rw [hh];linarith)
  rw [D_power,hh,hu]
  have := idx_pos z.2
  field_simp
  ring

theorem light_aux {a r k j t : ℝ} (hr : 0 < r) (ha : 0 < a) (hk : 0 < k)
    (hj : 1 ≤ j) (hrk : r ≤ t) (he : 0 < ε) (hs : ε*t < a*k) :
    1 / a < j / (ε / k) / r := by
  have hh := mul_le_mul_of_nonneg_right hj (mul_pos ha hk).le
  rw [div_div_eq_mul_div,lt_div_iff₀ hr,div_mul_eq_mul_div,div_lt_div_iff₀ ha he]
  linarith [mul_le_mul_of_nonneg_left hrk he.le]

theorem D_light (s : Orders (paired hd he hl) state (see b) N) (z : Samples d × Fin N)
    (hs : ε*((d:ℝ)*N) < (1-ε)*(d-1:ℝ)) (hz : see b z.1 ≠ state z.1) :
    1 / (1-ε) < (2:ℝ)^D s z := by
  have hε : 0 < 1-ε := by linarith
  have hδ := sub_pos.mpr (dreal hd)
  have hr := R_cap s z (fun y => (dim_see b y).le)
  have hj : 1 ≤ idx z.2 := by unfold idx; simp
  rw [D_power,given,kernel,if_neg hz]
  exact light_aux (R_pos s z) hε hδ hj hr he hs

theorem heavy_min
    (s : Orders (paired hd he hl) state (see true) N)
    (t : Orders (paired hd he hl) state (see false) N) (z : Samples d × Fin N)
    (hs : ε*((d:ℝ)*N) < (1-ε)*(d-1:ℝ)) :
    min ((2:ℝ)^D s z) ((2:ℝ)^D t z) = 1 / (1-ε) := by
  have e {b : Bool} (u : Orders (paired hd he hl) state (see b) N) :
      1 / (1-ε) ≤ (2:ℝ)^D u z := by
    by_cases h : see b z.1 = state z.1
    · exact (D_heavy u z hs h).ge
    exact (D_light u z hs h).le
  rcases Bool.eq_false_or_eq_true z.1.1 with h|h
  · rw [D_heavy s z hs (by simp [see,state,h]),min_eq_left (e t)]
  · rw [D_heavy t z hs (by simp [see,state,h]),min_eq_right (e s)]

end Info.Rank.Sharp
