import Information.ScaleWindow

/-! L10. One encoder sees the pair; one decoder has access only to the channel
    output. The weights need not sum to one. -/
noncomputable section
namespace Info.Scale
open Finset
open scoped Classical

abbrev Block (N : ℕ) := Σ i : Fin N, Fin (powTwo (i.val+1))
def pairWeight {N : ℕ} (w : ℕ → ℝ) (u : Block N) := w u.1.val / (2:ℝ)^(u.1.val+1)

def hidden (A : Chan) (N : ℕ) (w : ℕ → ℝ) :=
  if hn : 0 < N then
    letI : NeZero N := ⟨hn.ne'⟩
    peak (fun e : Block N → A.X => ∑ y, peak (fun u =>
      pairWeight w u * (A.W (e u)).p y))
  else 0

variable (A : Chan) {N b : ℕ} (w : ℕ → ℝ)

lemma layer_peak (k : ℕ) (e : Fin (powTwo k) → A.X) :
    (∑ y, peak (fun j => (A.W (e j)).p y)) / (2:ℝ)^k ≤ survival A k := by
  choose d hd using fun y : A.Y => at_peak (fun j => (A.W (e j)).p y)
  simp_rw [hd]
  simpa [hit,powTwo,survival] using (pm_best A (powTwo k)).2 e d

lemma hidden_le (hn : 0 < N) (hw : ∀ i : ℕ, i < N → 0 ≤ w i) :
    hidden A N w ≤ ∑ i ∈ range N, w i * survival A (i+1) := by
  letI : NeZero N := ⟨hn.ne'⟩
  rw [hidden,dif_pos hn, ← Fin.sum_univ_eq_sum_range]
  apply peak_le
  intro e
  let f (i : Fin N) (y : A.Y) := w i.val / (2:ℝ)^(i.val+1) *
    peak (fun j => (A.W (e ⟨i,j⟩)).p y)
  have h0 (i : Fin N) : 0 ≤ w i.val / (2:ℝ)^(i.val+1) :=
    div_nonneg (hw i i.isLt) (by positivity)
  calc
    _ ≤ ∑ y, ∑ i : Fin N, f i y := by
      refine sum_le_sum fun y _ => peak_le _ ?_
      rintro ⟨i,j⟩
      have hf (i : Fin N) : 0 ≤ f i y := by
        obtain ⟨k,hk⟩ := at_peak (fun j => (A.W (e ⟨i,j⟩)).p y)
        unfold f
        rw [hk]
        exact mul_nonneg (h0 i) (Law.nonneg _ _)
      exact (mul_le_mul_of_nonneg_left (le_peak (fun j => (A.W (e ⟨i,j⟩)).p y) j) (h0 i)).trans
        (single_le_sum (f:=fun i => f i y) (fun i _ => hf i) (mem_univ i))
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      unfold f
      rw [← mul_sum, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (layer_peak A (i.val+1) (fun j => e ⟨i,j⟩)) (hw i i.isLt)

abbrev Tag (b : ℕ) := Fin (powTwo b)
abbrev Seeds (N b : ℕ) := Fin N → Tag b

def seedLaw (N b : ℕ) : Law (Seeds N b) :=
  ⟨fun u => ∏ i, (uniform (powTwo b)).p (u i), fun u =>
    prod_nonneg (fun i _ => Law.nonneg _ _),by
    rw [← Fintype.prod_sum (κ:=fun _ : Fin N => Tag b) (fun i t => (uniform (powTwo b)).p t)]
    simp [Law.total]⟩

def alone (a u : Seeds N b) (i : Fin N) := ∀ j, u j = a j ↔ j = i

lemma alone_eq (a u : Seeds N b) (i : Fin N) :
    (if alone a u i then (1:ℝ) else 0) =
      ∏ j, if (u j = a j ↔ j = i) then (1:ℝ) else 0 := by
  by_cases h : alone a u i
  · rw [if_pos h]
    exact (prod_eq_one fun j _ => if_pos (h j)).symm
  · rw [if_neg h]
    unfold alone at h
    obtain ⟨j,hj⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm

lemma alone_probability (a : Seeds N b) (i : Fin N) :
    avg (seedLaw N b) (fun u => if alone a u i then 1 else 0) =
      (1 / (2:ℝ)^b) * (1 - 1 / (2:ℝ)^b)^(N-1) := by
  let w (j : Fin N) (t : Tag b) := (uniform (powTwo b)).p t *
    (if (t = a j ↔ j = i) then (1:ℝ) else 0)
  have he (j : Fin N) : ∑ t, w j t =
      if j=i then 1 / (2:ℝ)^b else (1 - 1 / (2:ℝ)^b) := by
    by_cases h : j = i
    · simp [w,h,uniform,powTwo,one_div]
    · have e (t : Tag b) : w j t = (uniform (powTwo b)).p t -
          if t = a j then (uniform (powTwo b)).p t else 0 := by
        by_cases h' : t = a j <;> simp [w,h,h']
      simp_rw [e]
      rw [sum_sub_distrib, Law.total, if_neg h]
      simp [uniform,powTwo,one_div]
  calc
    _ = ∏ j, ∑ t, w j t := by
      rw [Fintype.prod_sum (κ:=fun _ : Fin N => Tag b) w]
      refine sum_congr rfl fun u _ => ?_
      simp only [seedLaw,alone_eq,w,prod_mul_distrib]
    _ = _ := by
      simp_rw [he]
      rw [← mul_prod_erase _ _ (mem_univ i), if_pos rfl]
      congr 1
      rw [prod_congr rfl (g:=fun _ => 1 - 1/(2:ℝ)^b)
        (fun j hj => if_neg (mem_erase.mp hj).1),prod_const,card_erase_of_mem (mem_univ i)]
      simp

lemma alone_lower [NeZero N] (hw : ∀ i : ℕ, i < N → 0 ≤ w i)
    (e : Seeds N b → Block N → A.X) (y : A.Y) (a : Seeds N b)
    (j : ∀ i : Fin N, Fin (powTwo (i.val+1))) (c : Fin N → ℝ)
    (hc : ∀ u : Seeds N b, ∀ i, u i = a i →
      c i = pairWeight w ⟨i,j i⟩ * (A.W (e u ⟨i,j i⟩)).p y) :
    (∑ i, c i * ((1 / (2:ℝ)^b) * (1 - 1 / (2:ℝ)^b)^(N-1))) ≤
      avg (seedLaw N b) (fun u => peak (fun v => pairWeight w v * (A.W (e u v)).p y)) := by
  calc
    _ = avg (seedLaw N b) (fun u => ∑ i, c i * (if alone a u i then 1 else 0)) := by
      simp only [avg, mul_sum]
      rw [sum_comm (s:=univ (α:=Seeds N b))]
      refine sum_congr rfl fun i _ => ?_
      rw [← alone_probability a i, avg, mul_sum]
      exact sum_congr rfl fun u _ => mul_left_comm _ _ _
    _ ≤ _ := by
      refine avg_mono _ fun u _ => ?_
      by_cases ha : ∃ i, alone a u i
      · obtain ⟨i,hi⟩ := ha
        rw [sum_eq_single i]
        · rw [if_pos hi, mul_one, hc u i ((hi i).mpr rfl)]
          exact le_peak (fun v => pairWeight w v * (A.W (e u v)).p y) ⟨i,j i⟩
        · intro k _ hk
          have h : ¬alone a u k := fun h => hk ((hi k).mp ((h k).mpr rfl))
          simp [h]
        · simp
      · push_neg at ha
        simp only [ha, if_false, mul_zero, sum_const_zero]
        obtain ⟨v,hv⟩ := at_peak (fun v => pairWeight w v * (A.W (e u v)).p y)
        rw [hv]
        exact mul_nonneg (div_nonneg (hw _ v.1.isLt) (by positivity)) (Law.nonneg _ _)

def blockEq (k b : ℕ) : Tag b × Fin (powTwo k) ≃ Fin (powTwo (k+b)) :=
  Fintype.equivOfCardEq (by simp [Tag,powTwo,pow_add,mul_comm])

lemma hidden_lower (hn : 0 < N) (b : ℕ) (hw : ∀ i : ℕ, i < N → 0 ≤ w i) :
    (∑ i ∈ range N, w i * survival A (i+1+b)) * (1-1/(2:ℝ)^b)^(N-1) ≤ hidden A N w := by
  letI : NeZero N := ⟨hn.ne'⟩
  choose E D h using fun i : Fin N => (pm_best A (powTwo (i.val+1+b))).1
  let a : A.Y → Seeds N b := fun y i => ((blockEq (i.val+1) b).symm (D i y)).1
  let j := fun (y : A.Y) (i : Fin N) => ((blockEq (i.val+1) b).symm (D i y)).2
  let e : Seeds N b → Block N → A.X := fun u v =>
    E v.1 (blockEq (v.1.val+1) b (u v.1,v.2))
  let c := fun (y : A.Y) (i : Fin N) =>
    (w i.val / (2:ℝ)^(i.val+1)) * (A.W (E i (D i y))).p y
  let F := fun (u : Seeds N b) (y : A.Y) =>
    peak (fun v => pairWeight w v * (A.W (e u v)).p y)
  let fac := (1-1/(2:ℝ)^b)^(N-1)
  have hc (y : A.Y) (u : Seeds N b) (i : Fin N) (h : u i = a y i) :
      c y i = pairWeight w ⟨i,j y i⟩ * (A.W (e u ⟨i,j y i⟩)).p y := by
    simp [c,pairWeight,e,h,a,j]
  calc
    _ = ∑ y, ∑ i, c y i * (1/(2:ℝ)^b * fac) := by
      rw [sum_comm (s:=univ (α:=A.Y)), ← Fin.sum_univ_eq_sum_range, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [survival,h i,hit]
      rw [show (powTwo (i.val+1+b)).val = 2^(i.val+1+b) by rfl]
      simp only [c, ← sum_mul, ← mul_sum, Nat.cast_pow, Nat.cast_ofNat]
      unfold fac
      rw [pow_add (2:ℝ) (i.val+1) b]
      ring
    _ ≤ ∑ y, avg (seedLaw N b) (fun u => F u y) :=
      sum_le_sum fun y _ => alone_lower A w hw e y (a y) (j y) (c y) (hc y)
    _ = avg (seedLaw N b) (fun u => ∑ y, F u y) := by
      simp only [avg, mul_sum]
      rw [sum_comm]
    _ ≤ _ := by
      refine Law.avg_le _ _ fun u => ?_
      rw [hidden,dif_pos hn]
      exact le_peak (fun e : Block N → A.X => ∑ y, peak (fun v => pairWeight w v * (A.W (e v)).p y)) (e u)

theorem hide_level (A : Chan) (N b : ℕ) (w : ℕ → ℝ) (hn : 0 < N) (_hb : 0 < b)
    (hw : ∀ i : ℕ, i < N → 0 ≤ w i) :
    hidden A N w ≤ ∑ i ∈ range N, w i * survival A (i+1) ∧
    (∑ i ∈ range N, w i * survival A (i+1+b)) -
      (∑ i ∈ range N, w i) * ((N:ℝ)-1) / (2:ℝ)^b ≤ hidden A N w := by
  refine ⟨hidden_le A w hn hw,le_trans ?_ (hidden_lower A w hn b hw)⟩
  have hs : 0 ≤ ∑ i ∈ range N, w i * survival A (i+1+b) :=
    sum_nonneg fun i hi => mul_nonneg (hw i (mem_range.mp hi)) (pm_unit _ _).1
  have hle : ∑ i ∈ range N, w i * survival A (i+1+b) ≤ ∑ i ∈ range N, w i :=
    sum_le_sum fun i hi => mul_le_of_le_one_right (hw i (mem_range.mp hi)) (pm_unit _ _).2
  have hh : 1/(2:ℝ)^b ≤ 1 := one_div_le_one_div_of_le one_pos
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) |>.trans_eq (one_div_one)
  have hb := one_add_mul_le_pow (show -2 ≤ -(1/(2:ℝ)^b) by linarith) (N-1)
  rw [Nat.cast_sub hn,Nat.cast_one,← sub_eq_add_neg] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hs)
  have hp : 0 ≤ ((N:ℝ)-1)/(2:ℝ)^b := div_nonneg
    (sub_nonneg.mpr (Nat.one_le_cast.mpr hn)) (by positivity)
  have hb' := mul_le_mul_of_nonneg_right hle hp
  simp only [div_eq_mul_inv] at hb' ⊢
  linarith

end Info.Scale
