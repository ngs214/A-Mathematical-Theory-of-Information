import Information.ScaleDistance

noncomputable section
open Finset Sum
open scoped Classical
namespace Info.Scale
variable {X U : Type} [Fintype X] [Fintype U] [Nonempty U] (F : X → U → ℝ)
  (A B C : Chan)

theorem partition_gain (n : ℕ+) (e : Fin n → X → A.X) (d : Fin n → A.Y → U)
    (f : X → Fin n) :
    gain (tag A n) F (fun x => (e (f x) x, f x)) (fun y => d y.2 y.1) =
      ∑ i, gain A (rest F (univ.filter fun x => f x = i)) (e i) (d i) := by
  unfold gain
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [tag_eval,sum_eq_single (f x)]
  · simp [rest,avg]
  · intro j _ hj
    simp [rest,avg,hj.symm]
  · simp

theorem partition_plan (n : ℕ+) :
    incr A (J n) F = peak (fun f : X → Fin n =>
      ∑ i, value A (rest F (univ.filter fun x => f x = i))) - value A F := by
  rw [incr,value_equiv (times_tag A n)]
  congr 1
  apply le_antisymm
  · obtain ⟨e,d,h⟩ := achieve (tag A n) F
    let f := Prod.snd ∘ e
    apply le_trans _ (le_peak (fun g : X → Fin n =>
      ∑ i, value A (rest F (univ.filter fun x => g x = i))) f)
    rw [h]
    exact (partition_gain F A n (fun _ => Prod.fst ∘ e) (fun i y => d (y,i)) f).le.trans
      (sum_le_sum fun i _ => gain_le _ _ _ _)
  · apply peak_le
    intro f
    choose e d he using fun i => achieve A (rest F (univ.filter fun x => f x = i))
    simp_rw [he]
    rw [← partition_gain]
    exact gain_le _ _ _ _

def halfMix (A B : Chan) := random (1/2) (by constructor <;> norm_num) A B
def together := halfMix A (times (times A B) C)
def separate := halfMix (times A B) (times A C)

theorem interaction_eq :
    gamma A B C F = 2*(value (together A B C) F - value (separate A B C) F) := by
  rw [(change_background A B C F).2.2.1,together,separate,halfMix,halfMix,random_value,
    random_value,incr,incr]
  ring

theorem interaction_max (f : (X U : Type) → [Fintype X] → [Fintype U] → [Nonempty U] →
    (X → U → ℝ) → ℝ)
    (h : ∀ (X U : Type) [Fintype X] [Fintype U] [Nonempty U] (F : X → U → ℝ),
      f X U F = 2*(value A F - value B F)) :
    IsGreatest (decisions (fun _ => True) f) (2 * err B A) := by
  obtain ⟨D,hD⟩ := (unrestricted B.W A.W).2.2.1
  constructor
  · exact ⟨A.X,A.Y,_,_,_,D.matrix,trivial,D.nonneg,D.norm,
      (congrArg (fun s => 2*s) hD.symm).trans (h _ _ D.matrix).symm⟩
  · rintro _ ⟨X,U,fx,fu,nu,F,_,hf,hn,rfl⟩
    rw [h]
    rcases isEmpty_or_nonempty X with he|hnX
    ·
      obtain ⟨e,d,h1⟩ := achieve A F
      obtain ⟨f,g,h2⟩ := achieve B F
      rw [h1,h2]
      simp [gain,err_nn]
    have he := full_upper 1 zero_le_one B.W A.W F hf
    rw [one_mul] at he
    exact mul_le_mul_of_nonneg_left
      (he.trans (mul_le_of_le_one_left (loss_nonneg _ _ _) hn)) zero_le_two

theorem interaction_extrema :
    IsGreatest (decisions (fun _ => True) (fun _ _ _ _ _ F => gamma A B C F))
      (2*err (separate A B C) (together A B C)) ∧
    IsGreatest (decisions (fun _ => True) (fun _ _ _ _ _ F => -gamma A B C F))
      (2*err (together A B C) (separate A B C)) := by
  refine ⟨interaction_max _ _ _ (fun _ _ _ _ _ F => interaction_eq F _ _ _),
    interaction_max _ _ _ ?_⟩
  intro X U fx fu nu F
  dsimp only
  rw [interaction_eq]
  ring

theorem reference_pm (d m : ℕ+) :
    pm (J d) m = min 1 (d.val / (m.val:ℝ)) := by
  have hm := (Nat.cast_pos (α:=ℝ)).mpr m.pos
  rcases le_total m d with h|h
  · have he := (err_zero _ _).mpr ((J_ord m d).mpr h)
    rw [err,pm_loss,sub_eq_zero] at he
    change m.val ≤ d.val at h
    rw [min_eq_left ((one_le_div hm).mpr (Nat.cast_le.mpr h))]
    exact he.symm
  · have hd : Function.Injective (Fin.castLE (show d.val ≤ m.val from h)) := Fin.castLE_injective _
    let e := Function.invFun (Fin.castLE (show d.val ≤ m.val from h))
    have he := Function.leftInverse_invFun hd
    change d.val ≤ m.val at h
    rw [min_eq_right ((div_le_one hm).mpr (Nat.cast_le.mpr h))]
    apply le_antisymm
    · simpa [J] using pm_count (J d) m
    · apply le_trans _ ((pm_best (J d) m).2 e (Fin.castLE h))
      simp [hit,J,idChan,Law.pure,e,he _]

def guessPay (m : ℕ+) := Symmetry.supportReward (idChan (Fin m))

theorem ref_increment (a b m : ℕ+) :
    incr (J a) (J b) (guessPay m) =
      min 1 ((a.val*b.val:ℕ)/(m.val:ℝ)) - min 1 (a.val/(m.val:ℝ)) := by
  rw [incr,value_equiv (eqv_trans (times_tag _ _) (tag_link a b))]
  exact congrArg₂ (·-·) (reference_pm (a*b) m) (reference_pm a m)

theorem opposite_interactions :
    incr (J 1) (J 2) (guessPay 4) = 1/4 ∧
    incr (times (J 1) (J 2)) (J 2) (guessPay 4) = 1/2 ∧
    incr (J 1) (J 2) (guessPay 2) = 1/2 ∧
    incr (times (J 1) (J 2)) (J 2) (guessPay 2) = 0 := by
  have he : equiv (times (J 1) (J 2)) (J 2) := eqv_trans (times_comm _ _) (times_one _)
  have hh (m : ℕ+) : incr (times (J 1) (J 2)) (J 2) (guessPay m) =
      incr (J 2) (J 2) (guessPay m) := by
    rw [incr,incr,value_equiv he,value_equiv (times_equiv he ⟨le_rfl,le_rfl⟩)]
  rw [hh,hh,ref_increment,ref_increment,ref_increment,ref_increment]
  norm_num
end Info.Scale
