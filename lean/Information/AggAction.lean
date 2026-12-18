import Information.AggForms
noncomputable section
open Finset
open scoped Classical
namespace Info.Obs
open Bayes

variable {X : Type} {R T L : Form X} {s : ℝ} {a b : Col X}

def cut (R : Form X) (ha : NN a) : Form X := fun f => R (cutTest f a ha)
def act (P : Exp X) (R : Form X) : Form X := fun f => ∑ y, R (cutTest f (col P y) (col_nn P y))

theorem act_smul (P : Exp X) (s : ℝ) (R : Form X) : act P (s • R) = s • act P R := by
  funext f
  simp only [act,Pi.smul_apply,smul_eq_mul,mul_sum]

theorem act_sig (P Q : Exp X) : act P (sig Q) = sig (Bayes.prod P Q) :=
  funext fun f => (sig_prod _ _ f).symm

theorem act_ray (P : Exp X) (ha : NN a) : act P (ray a) = cut (sig P) ha := by
  funext f
  simp only [act,ray,cutTest,cut,sig,mul_comm]
  rfl

def Valid.c (u : Valid R) := u.choose
theorem Valid.pos (u : Valid R) : 0 < u.c := u.choose_spec.choose
def Valid.exp (u : Valid R) := (u.choose_spec.choose_spec).choose
theorem Valid.eq (u : Valid R) : R = u.c • sig u.exp := u.choose_spec.choose_spec.choose_spec

def op (R T : Form X) : Form X := if u : Valid R then u.c • act u.exp T else 0

theorem op_eval (u : Valid R) (T : Form X) : op R T = u.c • act u.exp T := dif_pos u

theorem op_smul (u : Valid R) (s : ℝ) (T : Form X) : op R (s • T) = s • op R T := by
  rw [op_eval u,act_smul,op_eval u,smul_comm]

theorem op_add (u : Valid R) (T L : Form X) : op R (T+L) = op R T + op R L := by
  rw [op_eval u,op_eval u,op_eval u,← smul_add]
  congr 1
  funext f
  simp [act,sum_add_distrib]

theorem op_sig (u : Valid R) (v : Valid T) :
    op R T = (u.c*v.c) • sig (Bayes.prod u.exp v.exp) := by
  rw [op_eval u]
  conv_lhs => arg 2; arg 2; rw [v.eq]
  rw [act_smul,act_sig,smul_smul]

theorem op_comm (u : Valid R) (v : Valid T) : op R T = op T R := by
  rw [op_sig u v,op_sig v u,sig_comm,mul_comm]

theorem Valid.op' (u : Valid R) (v : Valid T) : Valid (op R T) :=
  ⟨_,mul_pos u.pos v.pos,_,op_sig u v⟩

theorem op_cut (u : Valid R) (ha : NN a) : op R (ray a) = cut R ha := by
  rw [op_eval u,act_ray _ ha]
  conv_rhs => rw [u.eq]
  rfl

theorem cut_ray (ha : NN a) (b : Col X) : cut (ray b) ha = ray (a*b) := rfl

theorem cut_add (ha : NN a) (R T : Form X) : cut (R+T) ha = cut R ha + cut T ha := rfl

theorem cut_smul (ha : NN a) (s : ℝ) (R : Form X) : cut (s • R) ha = s • cut R ha := rfl

theorem NN.mul (ha : NN a) (hb : NN b) : NN (a*b) := fun i => mul_nonneg (ha i) (hb i)

theorem NN.inv (ha : NN a) : NN (a⁻¹) := fun i => inv_nonneg.mpr (ha i)

theorem cut_cut (ha : NN a) (hb : NN b) (R : Form X) :
    cut (cut R ha) hb = cut R (hb.mul ha) := by
  funext f
  unfold cut
  congr 1
  unfold cutTest
  simp only [mul_assoc]

variable [Fintype X]

theorem Valid.cut (u : Valid R) (ha : NN a) : Valid (cut R ha) :=
  (op_cut u ha) ▸ (u.op' (valid_ray ha))

variable [Nonempty X] {F : Exp X → ℝ}

theorem Score.H_op (h : Score F) (u : Valid R) (v : Valid T) :
    H F (op R T) = H F R * H F T := by
  rw [op_sig u v,h.H_eq (mul_pos u.pos v.pos),h.product]
  have eh : ∀ {L : Form X} (w : Valid L), H F L = w.c * F w.exp := by
    intro L w
    conv_lhs => rw [w.eq]
    exact h.H_eq w.pos _
  rw [eh u,eh v]
  ring

theorem Score.H_cut (h : Score F) (u : Valid R) (ha : NN a) :
    H F (cut R ha) = H F R * H F (ray a) := by
  rw [← op_cut u ha,h.H_op u (valid_ray ha)]

end Info.Obs
