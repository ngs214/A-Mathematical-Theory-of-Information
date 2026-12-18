import Information.AggSlope
noncomputable section
open Real
namespace Info.Agg

def jobProd (x y : Job) : Job := ⟨x.weight*y.weight,x.time*y.time,
    mul_nonneg x.nonneg y.nonneg,mul_pos x.pos y.pos⟩

def jobTensor (A B : Jobs) := B.flatMap fun y => A.map (fun x => jobProd x y)

theorem odds_mul (x y : Job) : odds (jobProd x y) = odds x * odds y := by
  simp only [odds,jobProd,mul_div_mul_comm]

theorem moment_cons (x : Job) (A : Jobs) (f : ℝ → ℝ) :
    moment (x::A) f = x.time * f (odds x) + moment A f := rfl

theorem moment_tensor (A B : Jobs) (f : ℝ → ℝ) :
    moment (jobTensor A B) f = moment B (fun v => moment A (fun u => f (u*v))) := by
  induction B with
  | nil => simp [moment,jobTensor]
  | cons y B ih =>
    have e : jobTensor A (y::B) = A.map (fun x => jobProd x y) ++ jobTensor A B := rfl
    rw [e,moment_add,ih]
    rw [moment_cons]
    clear ih e
    congr 1
    induction A with
    | nil => simp [moment]
    | cons x A ih =>
      simp only [List.map_cons,moment,List.sum_cons,odds_mul] at *
      rw [ih]
      simp only [jobProd]
      ring

theorem moment_comm (A B : Jobs) (f : ℝ → ℝ) :
    moment (jobTensor A B) f = moment (jobTensor B A) f := by
  rw [moment_tensor,moment_tensor]
  induction B with
  | nil =>
    induction A with
    | nil => simp [moment]
    | cons x A ih => simp [moment] at ih ⊢
  | cons y B ih =>
    rw [moment_cons,ih]
    clear ih
    induction A with
    | nil => simp [moment]
    | cons x A ih' =>
      simp only [moment,List.map_cons,List.sum_cons] at *
      rw [← ih']
      rw [mul_comm (odds y)]
      ring

theorem tensor_curve (A B : Jobs) {s : ℝ} (hs : 0 ≤ s) :
    curve (jobTensor A B) s = moment B (fun v => v * curve A (s/v)) := by
  rw [curve_integral,moment_tensor]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  congr 1
  induction A with
  | nil => simp [moment,curve]
  | cons x A ih =>
    dsimp only at ih ⊢
    rw [curve_cons,mul_add,← ih,moment_cons]
    congr 1
    rw [price_odds,mul_left_comm]
    congr 1
    rcases (div_nonneg y.nonneg y.pos.le).eq_or_lt with e|e
    · rw [show odds y = 0 from e.symm,mul_zero,min_eq_left hs,zero_mul]
    · rw [mul_min_of_nonneg _ _ (show 0 < odds y from e).le,mul_div_cancel₀ _
        (show 0 < odds y from e).ne',mul_comm (odds x)]

theorem tensor_congr {A B C D : Jobs}
    (h : ∀ s, 0 ≤ s → curve A s = curve C s) (k : ∀ s, 0 ≤ s → curve B s = curve D s)
    {s : ℝ} (hs : 0 ≤ s) : curve (jobTensor A B) s = curve (jobTensor C D) s := by
  have one {U V : Jobs} (e : ∀ t, 0 ≤ t → curve U t = curve V t) (T : Jobs) :
      curve (jobTensor U T) s = curve (jobTensor V T) s := by
    rw [tensor_curve _ _ hs,tensor_curve _ _ hs]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    dsimp only
    rw [e _ (div_nonneg hs (show 0 ≤ odds y from div_nonneg y.nonneg y.pos.le))]
  have comm (U V : Jobs) : curve (jobTensor U V) s = curve (jobTensor V U) s := by
    rw [curve_integral,curve_integral,moment_comm]
  rw [one h B,comm,one k C,comm]

def asJob (x : Pair) : Job := ⟨x.1.val,x.2.val,x.1.property.le,x.2.property⟩

theorem paired_integral (p : ℝ) (A : List Pair) :
    Z p A = moment (A.map asJob) (fun u => u^p) := by
  simp only [Z,moment,List.map_map,Function.comp_def,show term p = _ from funext (term_ratio p),asJob,odds]

theorem exchange_price (A : List Pair) {t : ℝ} (ht : 0 < t) :
    curve (A.map asJob) t = t * curve (A.map (asJob ∘ Prod.swap)) (1/t) := by
  induction A with
  | nil => simp [curve]
  | cons x A ih =>
    rw [List.map_cons,List.map_cons,curve_cons,curve_cons,mul_add,ih]
    simp only [price,asJob,Function.comp_apply,mul_min_of_nonneg _ _ ht.le,← mul_assoc,
      mul_div_cancel₀ _ ht.ne',one_mul,min_comm]
    rfl

theorem invisible (A : Jobs) (t : ℝ) (ht : 0 < t) {s : ℝ} (hs : 0 ≤ s) :
    curve (⟨0,t,le_rfl,ht⟩::A) s = curve A s := by
  rw [curve_cons,price]
  simp [min_eq_left (mul_nonneg hs ht.le)]

end Info.Agg
