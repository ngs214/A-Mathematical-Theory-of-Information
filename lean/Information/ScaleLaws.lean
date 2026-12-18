import Information.ScaleOps

/-! Algebra of information before taking the quotient. -/
noncomputable section
open Finset Sum
open scoped Classical
namespace Info.Scale
variable {A B C D : Chan}

theorem eqv_trans (h : equiv A B) (k : equiv B C) : equiv A C :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩

theorem eqv_symm (h : equiv A B) : equiv B A := ⟨h.2,h.1⟩

theorem plus_mono (h : A ≤ B) (k : C ≤ D) : plus A C ≤ plus B D := by
  apply (task_order _ _).mpr
  intro X U fx fu nx nu F _
  change value _ _ ≤ value _ _
  rw [plus_value,plus_value]
  apply peak_le
  intro s
  exact (add_le_add (value_mono h _) (value_mono k _)).trans
    (le_peak (fun t => value B (rest F t) + value D (rest F tᶜ)) s)

theorem times_mono_left (h : A ≤ B) (C : Chan) : times A C ≤ times B C := by
  apply (task_order _ _).mpr
  intro X U fx fu nx nu F _
  change value _ _ ≤ value _ _
  rw [times_value,times_value]
  apply peak_le
  intro f
  exact (value_mono h _).trans (le_peak (fun g => value B (response C F g)) f)

theorem times_mono (h : A ≤ B) (k : C ≤ D) : times A C ≤ times B D :=
  (times_mono_left h C).trans ((times_swap _ _).trans
    ((times_mono_left k B).trans (times_swap _ _)))

theorem times_equiv (h : equiv A B) (k : equiv C D) : equiv (times A C) (times B D) :=
  ⟨times_mono h.1 k.1,times_mono h.2 k.2⟩

theorem plus_ge (A B : Chan) : A ≤ plus A B := by
  apply recode inl (Sum.elim id (fun _ => Classical.choice A.ny))
  intro x g
  rw [left_eval]
  rfl

theorem plus_swap (A B : Chan) : plus A B ≤ plus B A := by
  apply recode Sum.swap Sum.swap
  intro x g
  change A.X ⊕ B.X at x
  cases x <;> simp only [Sum.swap_inl,Sum.swap_inr,left_eval,right_eval,Function.comp_apply]

theorem plus_comm (A B : Chan) : equiv (plus A B) (plus B A) :=
  ⟨plus_swap _ _,plus_swap _ _⟩

theorem plus_assoc (A B C : Chan) :
    equiv (plus (plus A B) C) (plus A (plus B C)) := by
  constructor
  · apply recode (Equiv.sumAssoc A.X B.X C.X) (Equiv.sumAssoc A.Y B.Y C.Y).symm
    intro x g
    change (A.X ⊕ B.X) ⊕ C.X at x
    rcases x with (x|x)|x <;> simp [left_eval,right_eval] <;>
      (repeat' first | rw [left_eval] | rw [right_eval]) <;> rfl
  · apply recode (Equiv.sumAssoc A.X B.X C.X).symm (Equiv.sumAssoc A.Y B.Y C.Y)
    intro x g
    change A.X ⊕ B.X ⊕ C.X at x
    rcases x with x|(x|x) <;> simp [left_eval,right_eval] <;>
      (repeat' first | rw [left_eval] | rw [right_eval]) <;> rfl

theorem times_assoc (A B C : Chan) :
    equiv (times (times A B) C) (times A (times B C)) := by
  constructor
  · apply recode (Equiv.prodAssoc A.X B.X C.X) (Equiv.prodAssoc A.Y B.Y C.Y).symm
    rintro ⟨⟨x,y⟩,z⟩ g
    simp [times_eval]
    rw [times_eval]
    simp only [times_eval]
    rfl
  · apply recode (Equiv.prodAssoc A.X B.X C.X).symm (Equiv.prodAssoc A.Y B.Y C.Y)
    rintro ⟨x,y,z⟩ g
    simp [times_eval]
    rw [times_eval]
    simp only [times_eval]
    rfl

theorem times_tag (A : Chan) (n : ℕ+) : equiv (times A (J n)) (tag A n) := by
  have he (x : A.X × Fin n) (g : A.Y × Fin n → ℝ) :
      avg ((times A (J n)).W x) g = avg ((tag A n).W x) g := by
    obtain ⟨x,i⟩ := x
    rw [times_eval,tag_eval]
    apply avg_congr
    intro y _
    simp [J,idChan,Law.pure,avg,ite_mul]
  exact ⟨recode id id he,recode id id fun x g => (he x g).symm⟩

theorem times_one (A : Chan) : equiv (times A (J 1)) A :=
  eqv_trans (times_tag A 1) (one_tag A)

theorem distrib (A B C : Chan) :
    equiv (times (plus A B) C) (plus (times A C) (times B C)) := by
  constructor
  · apply recode (Equiv.sumProdDistrib A.X B.X C.X) (Equiv.sumProdDistrib A.Y B.Y C.Y).symm
    rintro ⟨x,z⟩ g
    change A.X ⊕ B.X at x
    cases x <;> simp [times_eval,left_eval,right_eval,Equiv.sumProdDistrib] <;>
      (repeat' first | rw [left_eval] | rw [right_eval] | rw [times_eval]) <;>
      simp [left_eval,right_eval,times_eval] <;> rfl
  · apply recode (Equiv.sumProdDistrib A.X B.X C.X).symm (Equiv.sumProdDistrib A.Y B.Y C.Y)
    intro x g
    change (A.X × C.X) ⊕ (B.X × C.X) at x
    rcases x with ⟨x,z⟩|⟨x,z⟩ <;> simp [times_eval,left_eval,right_eval,Equiv.sumProdDistrib] <;>
      (repeat' first | rw [left_eval] | rw [right_eval] | rw [times_eval]) <;>
      simp [left_eval,right_eval,times_eval] <;> rfl

theorem product_loss (A B C : Chan) :
    loss 1 (times A C).W (times B C).W ≤ loss 1 A.W B.W := by
  obtain ⟨D,hD⟩ := (unrestricted (times A C).W (times B C).W).2.2.1
  rw [← hD]
  change value _ _ - value _ _ ≤ _
  rw [times_value,times_value]
  obtain ⟨f,hf⟩ := at_peak (fun f => value B (response C D.matrix f))
  rw [hf]
  have hg := full_upper 1 zero_le_one A.W B.W _ (response_nonneg C D.matrix D.nonneg f)
  rw [one_mul,response_N] at hg
  apply le_trans _ (hg.trans (mul_le_of_le_one_left (loss_nonneg _ _ _) D.norm))
  exact sub_le_sub_left (le_peak (fun g => value A (response C D.matrix g)) f) _

variable {X U : Type} [Fintype X] [Fintype U] [Nonempty U]
def incr (A B : Chan) (F : X → U → ℝ) := value (times A B) F - value A F
def gamma (A B C : Chan) (F : X → U → ℝ) := incr (times A C) B F - incr A B F

theorem change_background (A B C : Chan) (F : X → U → ℝ) :
    incr A (times B C) F = incr A B F + incr (times A B) C F ∧
    incr A (times B C) F = incr A C F + incr (times A C) B F ∧
    gamma A B C F = incr (times A B) C F - incr A C F ∧
    loss 1 (times A C).W (times (times A B) C).W ≤ loss 1 A.W (times A B).W := by
  have h₁ := value_equiv (times_assoc A B C) F
  have h₂ := value_equiv (eqv_trans (times_assoc A C B)
    (times_equiv (show equiv A A from ⟨le_rfl,le_rfl⟩) (times_comm C B))) F
  refine ⟨?_,?_,?_,product_loss _ _ _⟩ <;> simp only [gamma,incr] <;> linarith

end Info.Scale
