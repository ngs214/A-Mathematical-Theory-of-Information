import Information.AggErasure
noncomputable section
open Set Real
namespace Info.Obs
open Bayes

/-- An elementary dyadic sandwich for a calibrated function on the unit interval. -/
theorem calibrated {D : ℝ → ℝ} (b : ∀ x, D x ∈ Icc (0:ℝ) 1)
    (mul : ∀ {s t : ℝ}, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 → D (s*t) = D s * D t)
    (half : D (1/2) = 1/2) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : D x = x := by
  have hh : (1:ℝ)/2 ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have h₀ : D 0 = 0 := by
    have e := mul hh (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    rw [half,mul_zero] at e
    linarith
  have h₁ : D 1 = 1 := by
    have e := mul hh (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
    rw [mul_one,half] at e
    linarith
  have hp : ∀ {a : ℝ}, a ∈ Icc (0:ℝ) 1 → ∀ n : ℕ, D (a ^ n) = (D a) ^ n := by
    intro a ha n
    induction n with
    | zero => simp [h₁]
    | succ n ih =>
      rw [pow_succ,mul ⟨pow_nonneg ha.1 n,pow_le_one₀ ha.1 ha.2⟩ ha,ih,pow_succ]
  have hm : ∀ {a d : ℝ}, 0 ≤ a → a ≤ d → d ≤ 1 → D a ≤ D d := by
    intro a d ha he hd
    rcases (ha.trans he).eq_or_lt with e|e
    · rw [le_antisymm (he.trans_eq e.symm) ha,← e]
    have hs : a / d ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ha e.le,(div_le_one e).mpr he⟩
    calc
      _ = D (a/d * d) := by rw [div_mul_cancel₀ _ e.ne']
      _ = D (a/d) * D d := mul hs ⟨e.le,hd⟩
      _ ≤ D d := mul_le_of_le_one_left (b d).1 (b _).2
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,h₀]
  have sandwich : ∀ n : ℕ, x^n ≤ 2 * D x ^ n ∧ D x ^ n ≤ 2 * x ^ n := by
    intro n
    have ex := exists_pow_lt_of_lt_one (pow_pos h n) (show (1:ℝ)/2 < 1 by norm_num)
    classical
    let m := Nat.find ex
    have hm' : ((1:ℝ)/2)^m < x^n := Nat.find_spec ex
    have hm'' : ∀ {k : ℕ}, (1/2:ℝ)^k < x^n → m ≤ k := fun e => Nat.find_min' ex e
    have hn : x^n ≤ 1 := pow_le_one₀ h.le hx.2
    generalize m = m' at hm' hm''
    cases m' with
    | zero => exact False.elim ((not_lt_of_ge hn) (by simpa using hm'))
    | succ k =>
      have hlo : ((1:ℝ)/2)^(k+1) < x^n := hm'
      have hhi : x^n ≤ ((1:ℝ)/2)^k := le_of_not_gt fun e => (Nat.not_succ_le_self k) (hm'' e)
      have u := hm (pow_nonneg hh.1 _) hlo.le hn
      have v := hm (pow_nonneg h.le n) hhi (pow_le_one₀ hh.1 hh.2)
      rw [hp hh,hp hx,half,pow_succ] at u
      rw [hp hx,hp hh,half] at v
      rw [pow_succ] at hlo
      constructor <;> linarith
  have cancel : ∀ {a d : ℝ}, 0 ≤ d → (∀ n : ℕ, a^n ≤ 2*d^n) → a ≤ d := by
    intro a d hd he
    apply le_of_not_gt
    intro h'
    have ha' := hd.trans_lt h'
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show (0:ℝ)<1/2 by norm_num)
      ((div_lt_one ha').mpr h')
    rw [div_pow,div_lt_iff₀ (pow_pos ha' n)] at hn
    linarith [he n]
  exact le_antisymm (cancel h.le fun n => (sandwich n).2)
    (cancel (b _).1 fun n => (sandwich n).1)

variable {X : Type} [Fintype X] [Nonempty X] {F : Exp X → ℝ}

theorem Score.erase (h : Score F) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : F (U s) = s :=
  calibrated (D := fun u => F (U u)) (fun t => h.bound (U t)) h.erasure_mul h.half hs

end Info.Obs
