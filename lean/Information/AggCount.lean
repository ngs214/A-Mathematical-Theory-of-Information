import Information.AggBlock
noncomputable section
open Filter Topology Real
namespace Info.Agg

def ones (n : ℕ) : Block := List.replicate n unit

theorem ones_ne {n : ℕ} (hn : 0 < n) : ones n ≠ [] := by
  simp [ones,hn.ne']

theorem ones_add (m n : ℕ) : ones (m+n) = ones m ++ ones n :=
  List.replicate_add m n unit

variable {G : Score}

theorem ones_mul (h : AxB G) (h₁ : G [unit] = 0) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    G (ones (m*n)) = G (ones m) + G (ones n) := by
  induction m with
  | zero => contradiction
  | succ m ih =>
    rcases eq_or_ne m 0 with h0|h0
    · subst m
      rw [zero_add,one_mul,show ones 1 = [unit] from rfl,h₁,zero_add]
    have mpos := Nat.pos_of_ne_zero h0
    rw [Nat.succ_mul,ones_add,ones_add m 1]
    exact h.change (ones_ne mpos) (ones_ne (by decide : 0 < 1))
      (ones_ne (Nat.mul_pos mpos hn)) (ones_ne hn) (ih mpos) (by
        rw [show ones 1 = [unit] from rfl,h₁,zero_add])

theorem ones_pow (h : AxB G) (h₁ : G [unit] = 0) (m : ℕ) (hm : 0 < m) (j : ℕ) :
    G (ones (m^j)) = j * G (ones m) := by
  induction j with
  | zero => rw [pow_zero,show ones 1 = [unit] from rfl,h₁,Nat.cast_zero,zero_mul]
  | succ j ih =>
    rw [pow_succ,ones_mul h h₁ _ _ (pow_pos hm _) hm,ih,Nat.cast_succ]
    ring

theorem ones_le (h : AxB G) (h₁ : G [unit] = 0) (h₂ : G [unit,unit] = 1)
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : G (ones m) ≤ G (ones n) := by
  induction n,hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    apply ih.trans
    have k := h.order [unit] [unit,unit] (by simp) (by simp) (by rw [h₁,h₂]; norm_num)
      (ones (n-1)) []
    have h₃ : ones n = ones (n-1) ++ [unit] := by
      conv_lhs => rw [show n = (n-1)+1 by omega,ones_add]
      rfl
    rw [ones_add n 1,h₃]
    simpa only [List.append_nil,List.append_assoc,show ones 1 = [unit] from rfl,
      List.singleton_append] using k

theorem ones_log (h : AxB G) (h₁ : G [unit] = 0) (h₂ : G [unit,unit] = 1)
    (n : ℕ) (hn : 0 < n) : G (ones n) = logb 2 n := by
  have cmp : ∀ j : ℕ, (j : ℝ) * |G (ones n) - logb 2 n| ≤ 1 := by
    intro j
    let r := Nat.log 2 (n^j)
    have l : 2^r ≤ n^j := Nat.pow_log_le_self _ (pow_pos hn _).ne'
    have u : n^j ≤ 2^(r+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n^j)).le
    have gl := ones_le h h₁ h₂ (pow_pos (by decide : 0 < 2) _) l
    have gu := ones_le h h₁ h₂ (pow_pos hn _) u
    have h2 : G (ones 2) = 1 := h₂
    rw [ones_pow h h₁ _ (by decide),ones_pow h h₁ _ hn,h2,mul_one] at gl
    rw [ones_pow h h₁ _ hn,ones_pow h h₁ _ (by decide),h2,mul_one,Nat.cast_add,
      Nat.cast_one] at gu
    have ll := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by positivity : (0:ℝ)<2^r) (show (2:ℝ)^r ≤ (n:ℝ)^j by exact_mod_cast l)
    have lu := logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
      (by positivity : (0:ℝ)<(n:ℝ)^j) (show (n:ℝ)^j ≤ (2:ℝ)^(r+1) by exact_mod_cast u)
    rw [logb_pow,logb_pow,logb_self_eq_one (by norm_num),mul_one] at ll lu
    rw [Nat.cast_add,Nat.cast_one] at lu
    rw [← abs_of_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j),← abs_mul,abs_le]
    constructor <;> linarith
  by_contra ne
  have hp := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨j,hj⟩ := exists_nat_gt (1/|G (ones n) - logb 2 n|)
  exact (not_lt.mpr (cmp j)) ((div_lt_iff₀ hp).mp hj)

theorem between {x y : ℝ} (hx : 0 < x) (h : x < y) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ x < n/(m:ℝ) ∧ (n:ℝ)/m < y := by
  obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn h
  have hnum : 0 < r.num := Rat.num_pos.mpr (Rat.cast_pos.mp (hx.trans h₁))
  have he : (r:ℝ) = (r.num.toNat:ℝ)/r.den := by
    rw [Rat.cast_def,← Int.cast_natCast r.num.toNat,Int.toNat_of_nonneg hnum.le]
  rw [he] at h₁ h₂
  exact ⟨r.den,r.num.toNat,r.den_pos,by omega,h₁,h₂⟩

def val (G : Score) (A : Block) : ℝ := (2:ℝ)^(G A)
theorem val_pos (G : Score) (A : Block) : 0 < val G A := rpow_pos_of_pos (by norm_num) _
theorem log_val (G : Score) (A : Block) : logb 2 (val G A) = G A :=
  logb_rpow (by norm_num) (by norm_num)
theorem val_ones (h : AxB G) (h₁ : G [unit] = 0) (h₂ : G [unit,unit] = 1)
    {n : ℕ} (hn : 0 < n) : val G (ones n) = n := by
  unfold val
  rw [ones_log h h₁ h₂ n hn]
  exact rpow_logb (by norm_num) (by norm_num) (by positivity)

theorem val_bound (h : AxB G) {A B C D : Block}
    (ha : A ≠ []) (hb : B ≠ []) (hc : C ≠ []) (hd : D ≠ [])
    (k : ℝ) (hk : 0 < k) (hC : val G C ≤ k * val G A) (hD : val G D ≤ k * val G B) :
    val G (C++D) ≤ k * val G (A++B) := by
  have transfer : ∀ X Y : Block, val G Y ≤ k * val G X ↔ G Y - G X ≤ logb 2 k := by
    intro X Y
    rw [← logb_le_logb (by norm_num : (1:ℝ)<2) (val_pos _ _) (mul_pos hk (val_pos _ _)),
      logb_mul hk.ne' (val_pos _ _).ne',log_val,log_val,sub_le_iff_le_add]
  exact (transfer _ _).mpr
    (upper_iff.mpr h A B C D ha hb hc hd _ ((transfer _ _).mp hC) ((transfer _ _).mp hD))

/-- The two rational cuts only compare blocks with unit lists. No smoothness of
the concatenation operation is assumed, and no division by a F is needed. -/
theorem val_add (h : AxB G) (h₁ : G [unit] = 0) (h₂ : G [unit,unit] = 1)
    {A B : Block} (ha : A ≠ []) (hb : B ≠ []) :
    val G (A++B) = val G A + val G B := by
  have hx := val_pos G A
  have hy := val_pos G B
  have hz := val_pos G (A++B)
  apply le_antisymm
  · by_contra! lt
    obtain ⟨m,n,hm,hn,l,u⟩ := between (div_pos hy hx)
      (show val G B / val G A < (val G (A++B) - val G A)/val G A from
        (div_lt_div_iff_of_pos_right hx).mpr (by linarith))
    have hm' : (0:ℝ) < m := by positivity
    have t := val_bound h (ones_ne hm) (ones_ne hn) ha hb _ (div_pos hx hm')
      (by rw [val_ones h h₁ h₂ hm,div_mul_cancel₀ _ hm'.ne'])
      (by rw [val_ones h h₁ h₂ hn]; exact ((div_lt_iff₀ hx).mp l).le.trans (by apply le_of_eq; ring))
    rw [← ones_add,val_ones h h₁ h₂ (by omega),Nat.cast_add,mul_add,
      div_mul_cancel₀ _ hm'.ne'] at t
    have v := (lt_div_iff₀ hx).mp u
    rw [show val G A / m * n = (n:ℝ)/m * val G A by ring] at t
    linarith
  · by_contra! lt
    obtain ⟨m,n,hm,hn,l,u⟩ := between (show 0 < max ((val G (A++B)-val G A)/val G A)
      (val G B / val G A / 2) from lt_max_of_lt_right (by positivity))
      (show max ((val G (A++B)-val G A)/val G A) (val G B / val G A / 2) <
        val G B / val G A from max_lt
        ((div_lt_div_iff_of_pos_right hx).mpr (by linarith)) (by linarith [div_pos hy hx]))
    have hm' : (0:ℝ) < m := by positivity
    have t := val_bound h ha hb (ones_ne hm) (ones_ne hn) _ (div_pos hm' hx)
      (by rw [val_ones h h₁ h₂ hm,div_mul_cancel₀ _ hx.ne'])
      (by rw [val_ones h h₁ h₂ hn]; exact ((div_lt_iff₀ hm').mp u).le.trans (by apply le_of_eq; ring))
    rw [← ones_add,val_ones h h₁ h₂ (by omega),Nat.cast_add] at t
    have v := (div_lt_iff₀ hx).mp ((max_lt_iff.mp l).1)
    have t' : val G A + (n:ℝ)/m * val G A ≤ val G (A++B) := by
      rw [div_mul_eq_mul_div] at t
      replace t := (le_div_iff₀ hx).mp t
      rw [div_mul_eq_mul_div,← le_sub_iff_add_le']
      apply (div_le_iff₀ hm').mpr
      linarith
    linarith

end Info.Agg
