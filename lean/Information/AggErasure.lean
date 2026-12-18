import Information.AggSignature
noncomputable section
open Finset Real Set
open scoped Classical
namespace Info.Obs
open Bayes Tables

variable {X : Type} [Fintype X]

abbrev Form (X : Type) := Test X → ℝ
def ray (a : Col X) : Form X := fun f => f.f a
def NN (a : Col X) := ∀ i, 0 ≤ a i
def col (P : Exp X) (y : P.Y) : Col X := fun i => (P.W i).p y

omit [Fintype X] in
theorem col_nn (P : Exp X) (y : P.Y) : NN (col P y) := fun i => (P.W i).nonneg y

omit [Fintype X] in
theorem ray_scale {s : ℝ} (hs : 0 ≤ s) (a : Col X) : ray (s • a) = s • ray a :=
  funext fun f => f.scale s hs a

def fill (a : Col X) (ha : NN a) (ha' : ∀ i, a i ≤ 1) : Exp X :=
  ⟨Unit ⊕ X,fun i =>
    ⟨Sum.elim (fun _ => a i) (fun j => if j = i then 1-a i else 0),
     fun y => by
       cases y with
       | inl => exact ha i
       | inr j =>
         change 0 ≤ if j = i then 1-a i else 0
         split <;> linarith [ha' i],
     by simp [Fintype.sum_sum_type]⟩⟩

theorem sig_fill (a : Col X) (ha : NN a) (ha' : ∀ i, a i ≤ 1) :
    sig (fill a ha ha') = ray a := by
  funext f
  unfold sig fill
  rw [Fintype.sum_sum_type,Fintype.sum_unique, sum_eq_zero,add_zero]
  · rfl
  intro j _
  have e : (fun i => if j = i then 1 - a i else 0) = (1-a j) • atom j := by
    funext i
    by_cases h : j = i <;> simp [atom,h]
  change f.f (fun i => if j = i then 1-a i else 0) = 0
  rw [e]
  exact f.private_col _ (sub_nonneg.mpr (ha' j)) _

def mix (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (P Q : Exp X) : Exp X :=
  ⟨P.Y ⊕ Q.Y,fun i =>
    ⟨Sum.elim (fun y => q * (P.W i).p y) (fun z => (1-q) * (Q.W i).p z),
     fun y => by
       cases y with
       | inl => exact mul_nonneg hq.1 ((P.W _).nonneg _)
       | inr => exact mul_nonneg (sub_nonneg.mpr hq.2) ((Q.W _).nonneg _),
     by simp [Fintype.sum_sum_type,← mul_sum,Law.total]⟩⟩

omit [Fintype X] in
theorem sig_mix (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (P Q : Exp X) :
    sig (mix q hq P Q) = q • sig P + (1-q) • sig Q := by
  funext f
  unfold sig mix
  rw [Fintype.sum_sum_type,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_sum,mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun y _ => f.scale q hq.1 (col P y))
    (sum_congr rfl fun y _ => f.scale (1-q) (sub_nonneg.mpr hq.2) (col Q y))

def U (s : ℝ) : Exp X :=
  if h : s ∈ Icc (0:ℝ) 1 then fill (fun _ => s) (fun _ => h.1) (fun _ => h.2)
  else fill 0 (fun _ => le_rfl) (fun _ => zero_le_one)

theorem sig_U {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : sig (U (X := X) s) = s • ray 1 := by
  rw [U,dif_pos hs,sig_fill,← ray_scale hs.1]
  exact congrArg ray (funext fun i => (mul_one s).symm)

omit [Fintype X] in
theorem sig_prod (P Q : Exp X) (f : Test X) :
    sig (Bayes.prod P Q) f = ∑ y, sig Q (cutTest f (col P y) (col_nn P y)) := by
  unfold sig Bayes.prod
  rw [Fintype.sum_prod_type]
  rfl

omit [Fintype X] in
theorem sig_comm (P Q : Exp X) : sig (Bayes.prod P Q) = sig (Bayes.prod Q P) := by
  funext f
  unfold sig Bayes.prod
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  simp only [Law.prod,mul_comm]

theorem sig_erasure (P : Exp X) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    sig (Bayes.prod (U s) P) = s • sig P := by
  rw [sig_comm]
  funext f
  rw [sig_prod]
  simp only [sig_U hs,Pi.smul_apply,smul_eq_mul,ray,cutTest,mul_one,mul_sum]
  simp only [sig,mul_sum]
  rfl

structure Score (F : Exp X → ℝ) : Prop where
  bound (P) : F P ∈ Icc (0:ℝ) 1
  invariant (P Q : Exp X) : Equivalent Set.univ P.W Q.W → F P = F Q
  product (P Q : Exp X) : F (Bayes.prod P Q) = F P * F Q
  half : F (U (1/2)) = 1/2

def dilute (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (P : Exp X) := mix q hq P (U 1)

def Dilution (F : Exp X → ℝ) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : Prop :=
  ∀ P Q, F P = F Q → F (dilute q hq P) = F (dilute q hq Q)

def Affine (F : Exp X → ℝ) : Prop :=
  ∀ (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) P Q, F (mix q hq P Q) = q * F P + (1-q) * F Q

variable [Nonempty X] {F : Exp X → ℝ}

theorem Score.resp (h : Score F) {P Q} (e : sig P = sig Q) : F P = F Q :=
  h.invariant _ _ ((sig_iff _ _).mp (congrFun e))

theorem Score.erasure_mul (h : Score F) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    F (U (s*t)) = F (U s) * F (U t) := by
  rw [← h.product]
  apply h.resp
  rw [sig_erasure _ hs,sig_U ht,smul_smul,
    sig_U (show s*t ∈ Icc (0:ℝ) 1 from ⟨mul_nonneg hs.1 ht.1,mul_le_one₀ hs.2 ht.1 ht.2⟩)]

end Info.Obs
