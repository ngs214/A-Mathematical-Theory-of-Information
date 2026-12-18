import Information.RankConditional

/-! Keeping the first label, reversing a fair coin, and following the
    reference row through successive observations. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X Y Z T : Type} [Fintype Y] [Fintype Z] [Fintype T]

def jointBy (K : Channel X Y) (W : Y → Channel X Z) : Channel X (Y × Z) :=
  fun i => linked (K i) (fun y => W y i)

lemma conditionals (K : Channel X Y) (J : Channel X (Y × Z))
    (hj : projects K J Prod.fst) :
    ∃ W : Y → Channel X Z, (∀ i y z, (J i).p (y,z) = (K i).p y * (W y i).p z) ∧
    ∀ i y, i ∈ branch K y → ∀ z, (W y i).p z = (J i).p (y,z) / (K i).p y := by
  have hs (i y) : ∑ z, (J i).p (y,z) = (K i).p y := by
    rw [hj i y,Fintype.sum_prod_type,sum_comm]
    simp
  let W : Y → Channel X Z := fun y i => if h : 0 < (K i).p y then
    ⟨fun z => (J i).p (y,z) / (K i).p y,fun z => div_nonneg ((J i).nonneg _) h.le,
      by rw [← sum_div,hs,div_self h.ne']⟩ else (J i).map Prod.snd
  refine ⟨W,fun i y z => ?_,fun i y hy z => by simp [W,show 0 < (K i).p y from hy]⟩
  rcases ((K i).nonneg y).eq_or_lt with he|he
  · rw [← he,zero_mul]
    exact le_antisymm ((single_le_sum (s:=univ) (f:=fun u => (J i).p (y,u))
      (fun _ _ => (J i).nonneg _) (mem_univ z)).trans_eq ((hs i y).trans he.symm)) ((J i).nonneg _)
  · simp [W,he,mul_div_cancel₀ _ he.ne']

def retains (K : Channel X Y) (W : Y → Channel X Z) (V : Y → Channel X T) :=
  ∃ D : Y → Channel Z T, ∀ i y v, (jointBy K V i).p (y,v) =
      ∑ z, (jointBy K W i).p (y,z) * (D y z).p v

lemma retaining_iff (K : Channel X Y) (W : Y → Channel X Z) (V : Y → Channel X T) :
    retains K W V ↔ ∀ y, Supplies (branch K y) (W y) (V y) := by
  constructor
  · rintro ⟨D,h⟩ y
    refine ⟨D y,fun i hi v => ?_⟩
    apply mul_left_cancel₀ (show (K i).p y ≠ 0 from (show 0 < (K i).p y from hi).ne')
    simpa only [jointBy,linked,mul_assoc,mul_sum] using h i y v
  · intro h
    choose D hD using h
    refine ⟨D,fun i y v => ?_⟩
    rcases ((K i).nonneg y).eq_or_lt with he|he
    · simp [jointBy,linked,← he]
    simp only [jointBy,linked,hD y i he v,mul_sum,mul_assoc]

def coinExp (X : Type) : Exp X :=
  ⟨Bool,fun _ => ⟨fun _ => 1/2,fun _ => by norm_num,by norm_num⟩⟩

def coinAnswer (X : Type) [Fintype X] (s : Bool) (b : Bool) : Channel X (Option X) :=
  fun i => Info.Law.pure (if b = s then some i else none)

theorem flip_coin (X : Type) [Fintype X] : iso
    (refineExp (coinExp X) (coinAnswer X true))
    (refineExp (coinExp X) (coinAnswer X false)) := by
  apply col_iso _ _ (Equiv.prodCongr ((show Function.Involutive Bool.not from Bool.not_not).toPerm) (Equiv.refl (Option X)))
  rintro i ⟨b,x⟩
  cases b <;> rfl

variable [Fintype X]

lemma reference_joint (p : Info.Law X) (K : Channel X Y) (W : Y → Channel X Z) (y : Y) (z : Z) :
    (reference p (jointBy K W)).p (y,z) = ∑ i, p.p i * (K i).p y * (W y i).p z := by
  simp [reference,mass,jointBy,linked,mul_assoc]

lemma ray_pos (p : Info.Law X) (K : Channel X Y) {i : X} (hi : 0 < p.p i) {s : ℝ} (hs : s < 1) :
    0 < ray p K i s := by
  obtain ⟨y,hy⟩ := law_live (K i)
  rw [ray_eq p K i hs]
  apply sum_pos' _ ⟨y,mem_univ _,?_⟩
  · intro z _
    split
    · exact le_rfl
    exact mul_nonneg ((K i).nonneg _) (rpow_nonneg
      (div_nonneg ((reference p K).nonneg _) ((K i).nonneg _)) _)
  · rw [if_neg hy.ne']
    exact mul_pos hy (rpow_pos_of_pos (div_pos (reference_pos p K hi hy.ne') hy) _)

lemma L_chain (p : Info.Law X) (K : Channel X Y) (J : Channel X Z) (R : Channel X T)
    {i : X} (hi : 0 < p.p i) {s : ℝ} (hs : s < 1) :
    L p K R i s = L p K J i s + L p J R i s := by
  have hk := (ray_pos p K hi hs).ne'
  have hj := (ray_pos p J hi hs).ne'
  have hr := (ray_pos p R hi hs).ne'
  simp only [L,retained,if_neg hk,if_neg hj,logb_div hr hk,logb_div hj hk,logb_div hr hj]
  ring

end Info.Rank
