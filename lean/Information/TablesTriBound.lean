import Information.TablesTriangle

noncomputable section
open Finset
open scoped Classical
namespace Info.Triangle
open Bayes Tables

def gap (D : Exp X) := max (err (prod A D) J) (err J (prod A D))

theorem lower (D : Exp X) : (1:ℝ)/10 ≤ gap D := by
  have h₁ := (exact_gain (prod A D) J).2 (Set.mem_range_self G)
  have h₂ := (exact_gain J (prod A D)).2 (Set.mem_range_self H)
  have eg : increment A J G - increment A (prod A D) G ≤ gap D := by
    rw [increment,increment,Profile.cancel]
    exact h₁.trans (le_max_left _ _)
  have eh : increment A (prod A D) H - increment A J H ≤ gap D := by
    rw [increment,increment,Profile.cancel]
    exact h₂.trans (le_max_right _ _)
  rw [desired.1] at eg
  rw [desired.2] at eh
  obtain ⟨hg,hh⟩ := gains D
  linarith [triangle_TV (D.W 0) (D.W 1) (D.W 2)]

variable {U V : Type} [Fintype U] [Fintype V]

def retain (D : X → Channel U V) : Channel (X × U) (X × V) :=
  fun a => (Law.pure a.1).prod (D a.1 a.2)

theorem mix_row (K : Channel X (X × U)) (P : X → Channel X U)
    (hK : ∀ x z u, (K x).p (z,u) = (A.W x).p z * (P z x).p u)
    (D : X → Channel U V) (x z : X) (v : V) :
    (post K (retain D) x).p (z,v) = (A.W x).p z * (post (P z) (D z) x).p v := by
  simp only [post,Fintype.sum_prod_type,retain,Law.prod,Law.pure,hK,
    ite_mul,one_mul,zero_mul,mul_ite,mul_zero,← ite_sum_zero,sum_ite_eq',mem_univ,if_true,
    mul_sum,mul_assoc]

theorem weighted_tv (K J' : Channel X (X × V)) (P Q : X → Channel X V)
    (hK : ∀ x z v, (K x).p (z,v) = (A.W x).p z * (P z x).p v)
    (hJ : ∀ x z v, (J' x).p (z,v) = (A.W x).p z * (Q z x).p v)
    (x : X) :
    TV (K x) (J' x) = ∑ z : X, (A.W x).p z * TV (P z x) (Q z x) := by
  rw [tv_common,common_eq,Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  rw [tv_common,common_eq,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [hK,hJ,one_mul,one_mul,mul_max_of_nonneg _ _ ((A.W x).nonneg z),mul_zero,mul_sub]

theorem error_bound [Nonempty V] (K : Channel X (X × U)) (J' : Channel X (X × V))
    (P : X → Channel X U) (Q : X → Channel X V) (D : X → Channel U V)
    (hK : ∀ x z u, (K x).p (z,u) = (A.W x).p z * (P z x).p u)
    (hJ : ∀ x z v, (J' x).p (z,v) = (A.W x).p z * (Q z x).p v)
    (hb : ∀ x, (∑ z : X, (A.W x).p z * TV (Q z x) (post (P z) (D z) x)) ≤ 1/10) :
    error K J' ≤ 1/10 := by
  let T := post K (retain D)
  have hx : Supplies Set.univ K T := ⟨retain D,fun _ _ _ => rfl⟩
  apply ((comparison K J').1.2
    (show peak (fun s => TV (J' s) (T s)) ∈ _ from ⟨T,hx,rfl⟩)).trans
  apply peak_le
  intro x
  rw [weighted_tv J' T Q (fun z => post (P z) (D z)) hJ (mix_row K P hK D)]
  exact hb x

def Q (z : X) : Channel X Bool := fun x => Law.pure (ans x z)

def tri (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : a+b+c = 1) : Law X :=
  ⟨fun i => if i = 0 then a else if i = 1 then b else c, fun i => by
    dsimp; split_ifs <;> assumption, by
    rw [Fin.sum_univ_three]
    simpa [show (2:X) ≠ 1 by decide,show (2:X) ≠ 0 by decide] using he⟩

def D : Channel X X := fun x =>
  if x = 0 then tri (3/5) (2/5) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
  else if x = 1 then tri (3/10) (2/5) (3/10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  else tri 0 (2/5) (3/5) le_rfl (by norm_num) (by norm_num) (by norm_num)

def fair : Law Bool := ⟨fun _ => 1/2,fun _ => by norm_num,by norm_num⟩

def forward (z : X) : Channel X Bool := fun i =>
  if z = 1 then (if i = 1 then fair else Law.pure (decide (i = 2))) else Law.pure false

def backwards (z : X) : Channel Bool X := fun b =>
  if z = 1 then D (if b then 2 else 0)
  else if z = 2 then tri (2/5) (2/5) (1/5) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  else tri (1/5) (2/5) (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Info.Triangle
