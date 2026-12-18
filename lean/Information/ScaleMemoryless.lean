import Information.ScaleRounding
import Information.Criterion

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Scale

variable (A : Chan) {p K t : ℝ}
def iid : SeriesChan
  | 0 => J 1
  | n+1 => times (iid n) A

def capacity := Cp A 1

theorem capacity_max : IsGreatest (Set.range (mutualInfo A)) (capacity A) := by
  simpa [capacity,Ip] using cap_max A zero_lt_one

theorem mutual_pure (x : A.X) : mutualInfo A (Law.pure x) = 0 := by
  have he (y : A.Y) : out A (Law.pure x) y = (A.W x).p y := by
    simp [out,Law.pure]
  rw [mutualInfo,sum_eq_single x]
  · apply sum_eq_zero
    intro y _
    rw [he]
    rcases ((A.W x).nonneg y).eq_or_lt with h|h
    · simp [← h]
    · simp [div_self h.ne',bits]
  · intro i _ hi
    simp [Law.pure,hi.symm]
  · simp

theorem capacity_nn : 0 ≤ capacity A :=
  (capacity_max A).2 ⟨_,mutual_pure A (Classical.arbitrary _)⟩

theorem iid_inputs (n : ℕ) : Fintype.card (iid A n).X = Fintype.card A.X ^ n := by
  induction n with
  | zero => simp [iid,J]
  | succ n ih => simp [iid,times,pow_succ,ih]

def inputSize (n : ℕ) : ℕ+ := ⟨Fintype.card (iid A n).X, Fintype.card_pos⟩

theorem iid_rate : Tendsto (rate (inputSize A)) atTop (𝓝 (bits (Fintype.card A.X))) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [rate,inputSize,iid_inputs,Nat.cast_pow,bits,Real.logb,Real.log_pow]
  have h := (Nat.cast_pos (α:=ℝ)).mpr hn
  field_simp
  ring

theorem Cp_iid (hp : 0 < p) (n : ℕ) : Cp (iid A n) p = n * Cp A p := by
  have he : Dp (iid A n) p = (2:ℝ)^(n*Cp A p) := by
    induction n with
    | zero => rw [iid,Dp_ref _ hp]; simp
    | succ n ih =>
      rw [iid,Dp_product _ _ hp,ih,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
        Real.rpow_add zero_lt_two,Dp]
  exact (rpow_right_inj zero_lt_two one_lt_two.ne').mp he

theorem moving_order (ht : 0 < t) :
    Tendsto (fun n : ℕ => (n:ℝ)/(n-t)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (n:ℝ)*((n:ℝ)/(n-t)-1)) atTop (𝓝 t) := by
  have he : ∀ᶠ n : ℕ in atTop, t < (n:ℝ) := tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop _)
  have hl := (tendsto_const_nhds (x:=t)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h1 := (tendsto_const_nhds (x:=(1:ℝ))).sub hl
  rw [sub_zero] at h1
  have h2 : Tendsto (fun n : ℕ => (n:ℝ)/(n-t)) atTop (𝓝 1) := by
    have hh := h1.inv₀ one_ne_zero
    rw [inv_one] at hh
    apply hh.congr'
    filter_upwards [he] with n hn
    rw [← div_self (ht.trans hn).ne',← sub_div,inv_div]
  refine ⟨h2,?_⟩
  have h3 := h2.mul_const t
  rw [one_mul] at h3
  apply h3.congr'
  filter_upwards [he] with n hn
  field_simp [(sub_pos.mpr hn).ne']

theorem iid_moving (hk : bits (Fintype.card A.X) < K) (ht : 0 < t) :
    Tendsto (fun n : ℕ => Chat (iid A n) (words K n) ((n:ℝ)/(n-t)) / n)
      atTop (𝓝 (capacity A)) := by
  have h0 : 0 ≤ bits (Fintype.card A.X) := bits_nonneg ⟨_,Fintype.card_pos⟩
  have he := ratio_zero (iid_rate A) (words_rate (h0.trans hk.le)) hk
  have ha := (tendsto_const_nhds (x:=(1:ℝ))).sub he
  rw [sub_zero] at ha
  obtain ⟨h1,h2⟩ := moving_order ht
  have hc := tend_Cp A h1 zero_lt_one
  have hb := (((ha.log one_ne_zero).div_const (log 2)).neg).div h2 ht.ne'
  rw [log_one,zero_div,neg_zero,zero_div] at hb
  have he' : ∀ᶠ n : ℕ in atTop, t < (n:ℝ) ∧
      Fintype.card (iid A n).X < (words K n).val := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop t),
      he.eventually (gt_mem_nhds zero_lt_one)] with n hn hl
    exact ⟨hn,Nat.cast_lt.mp ((div_lt_one (Nat.cast_pos.mpr (words K n).pos)).mp hl)⟩
  have hd := hc.sub hb
  rw [sub_zero] at hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hd hc
  · filter_upwards [he'] with n hn
    have hp : 1 < (n:ℝ)/(n-t) := (one_lt_div (sub_pos.mpr hn.1)).mpr (sub_lt_self _ ht)
    have hr := (rounded_gap _ _ hp hn.2).2
    rw [Cp_iid _ (zero_lt_one.trans hp)] at hr
    have hu := div_le_div_of_nonneg_right hr (Nat.cast_nonneg n : (0:ℝ) ≤ _)
    rw [sub_div,mul_div_cancel_left₀ _ (ht.trans hn.1).ne',div_div,
      mul_comm ((n:ℝ)/(n-t)-1) (n:ℝ)] at hu
    exact sub_le_comm.mp hu
  · filter_upwards [he'] with n hn
    have hp : 0 < (n:ℝ)/(n-t) := div_pos (ht.trans hn.1) (sub_pos.mpr hn.1)
    rw [div_le_iff₀ (ht.trans hn.1),mul_comm _ (n:ℝ),← Cp_iid A hp]
    exact Chat_le _ _ hp

theorem iid_first : FirstEquiv (iid A) (ref (capacity A)) := by
  obtain ⟨K,hK⟩ := exists_gt (max (capacity A) (bits (Fintype.card A.X)))
  exact first_of_moving (capacity_nn A) (max_lt_iff.mp hK).1
    (fun _ ht => iid_moving A (max_lt_iff.mp hK).2 ht)

end Info.Scale
