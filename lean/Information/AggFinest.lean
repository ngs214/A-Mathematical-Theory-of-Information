import Information.RankMinimum
import Information.RankAll
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Rank

variable {I J Y : Type} [Fintype I] [Fintype J] [Fintype Y] {r : ℝ} {N M d : ℕ}

theorem sPower_mono (r : ℝ) : Monotone (fun N => sPower N r) := by
  intro n m e
  exact sum_le_sum_of_subset_of_nonneg (range_mono e) (fun i _ _ => by positivity)

theorem sPower_average (hn : 0 < N) (r : ℝ) :
    sPower N r / h N = (aux hn).mean (fun j => idx j ^ (1+r)) := by
  rw [sPower_eq,sum_div,Law.mean]
  apply sum_congr rfl
  intro j _
  have hp := idx_pos j
  have hh := h_pos hn
  simp only [aux,rpow_add hp,rpow_one]
  field_simp
  ring

theorem uniform_winner (a : Law I) (hn : 0 < N) :
    ∃ s : Sorted (a.pair (z hn (-1))).mass,
      ∀ j : Fin N, s.rank (winner a,j) = G (z hn (-1)) j := by
  let b := z hn (-1)
  refine ⟨⟨rowOrder a b,?_⟩,rowOrder_winner a b⟩
  intro x y e
  have k : (sort a.mass).ord x.1 ≤ (sort a.mass).ord y.1 := by
    simp only [rowOrder,Equiv.trans_apply,Equiv.prodCongr_apply,Fin.le_def,finCongr_apply,
      Fin.coe_cast,finProdFinEquiv_apply_val,Prod.map_fst,Prod.map_snd] at e
    by_contra! h
    have he : ((sort a.mass).ord y.1).val + 1 ≤ ((sort a.mass).ord x.1).val := h
    have h' := Nat.mul_le_mul_left (Fintype.card (Fin N)) he
    rw [Nat.mul_add,Nat.mul_one] at h'
    have hh := ((sort b.mass).ord y.2).isLt
    omega
  simp only [Law.pair,b,z_low]
  exact mul_le_mul_of_nonneg_right ((sort a.mass).sorted k) (by positivity)

theorem exact_low_squeeze (a : Law I) (hn : 0 < N) (hr : r ≤ -1) (hd : Fintype.card I ≤ d) :
    let b := z hn (-1)
    best a ≤ moment (a.pair b) (G (a.pair b)) r / moment b (G b) r ∧
    moment (a.pair b) (G (a.pair b)) r / moment b (G b) r ≤
      (sPower (d*N) r / sPower N r) * best a := by
  refine ⟨low_order_compare a _ (by linarith),?_⟩
  dsimp only
  rw [div_le_iff₀ (moment_pos _ _),moment_uniform]
  apply (moment_max a hn r).trans
  have hp : 0 < best a := a.pos _
  have hs := sPower_pos hn r
  apply (mul_le_mul_of_nonneg_left (sPower_mono r (Nat.mul_le_mul_right N hd))
    (by positivity : 0 ≤ best a * (1 / (N:ℝ)))).trans_eq
  field_simp
  ring

variable {F : Y → Type} [∀ y, Fintype (F y)] (P : Law Y) (A : ∀ y, Law (F y))

theorem finer_shortfall (hn : 0 < N) (hr : r ≤ -1) (hd : ∀ y, Fintype.card (F y) ≤ d) :
    target P A r - increment P A (z hn (-1)) r ≤
      logb 2 (sPower (d*N) r / sPower N r) / |r| ∧
    logb 2 (sPower (d*N) r / sPower N r) / |r| ≤ logb 2 (h (d*N)/h N) := by
  have hr' : r < 0 := by linarith
  obtain ⟨y⟩ := P.nonempty
  have hp := (Fintype.card_pos_iff.mpr (A y).nonempty).trans_le (hd y)
  have hl := Nat.le_mul_of_pos_left N hp
  have hc := (one_le_div (sPower_pos hn r)).mpr (sPower_mono r hl)
  have hb : 0 < P.mean (fun y => best (A y)) := P.mean_pos fun y => (A y).pos _
  constructor
  · have hm := P.mean_mono (fun y => (exact_low_squeeze (A y) hn hr (hd y)).2)
    rw [Law.mean_smul] at hm
    have he := log_mono _ _ (ratio_pos P A (z hn (-1)) r) hm
    rw [logb_mul (one_pos.trans_le hc).ne' hb.ne'] at he
    rw [target_low P A hr,increment_nonzero _ _ _ hr'.ne,abs_of_neg hr',
      div_neg,← neg_div,← sub_div,div_le_iff_of_neg hr',div_mul_cancel₀ _ hr'.ne]
    linarith
  have hq := (div_le_div_iff₀ (sPower_pos hn r) (h_pos hn)).mpr
    ((sPower_h_ratio hr hl).trans_eq (mul_comm _ _))
  have hl' := log_mono _ _ (one_pos.trans_le hc) hq
  have hq' := logb_nonneg (by norm_num : (1:ℝ)<2) hc
  rw [abs_of_neg hr']
  exact (div_le_self hq' (by linarith : 1 ≤ -r)).trans hl'

end Info.Rank
