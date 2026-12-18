import Information.RankExchange

/-! Choose one linear functional orthogonal to a but not to the other
    columns or to the perturbed basis vector. -/
noncomputable section
namespace Info.Rank.Exchange
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X : Type} [Fintype X] {A : Exp X} (L : Exchange A)

def residual (x : X → ℝ) (k : X) := (∑ j, L.a j) * x k - (∑ j, x j) * L.a k
def centered (v : X → ℝ) (k : X) := v k * (∑ j, L.a j) - proj v L.a

lemma center_proj (v x : X → ℝ) : proj (L.centered v) x = proj v (L.residual x) := by
  calc
    _ = (∑ j, L.a j) * proj v x - proj v L.a * (∑ j, x j) := by
      conv_rhs => lhs; rw [proj,mul_sum]
      conv_rhs => rhs; rw [mul_sum]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by dsimp only [centered]; ring
    _ = _ := by
      conv_lhs => lhs; rw [proj,mul_sum]
      conv_lhs => rhs; rw [proj,sum_mul]
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by dsimp only [residual]; ring

lemma residual_ne (hr : reducedExp A) (z : A.Y) : L.residual (L.t z) ≠ 0 := by
  have ha : 0 < ∑ j, L.a j :=
    sum_pos' (fun j _ => (A.W j).nonneg _) ⟨L.i,mem_univ _,L.pi⟩
  obtain ⟨i,hi⟩ := L.t_live hr z
  have ht : 0 < ∑ j, L.t z j :=
    sum_pos' (fun j _ => L.t_nn _ j) ⟨i,mem_univ _,hi⟩
  intro he
  apply L.t_distinct hr z
  refine ⟨_,div_pos ht ha,fun k => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff ha.ne',mul_comm]
  exact sub_eq_zero.mp (congrFun he k)

def unitI (k : X) : ℝ := if k = L.i then 1 else 0

lemma unit_ne : L.residual L.unitI ≠ 0 := by
  intro he
  have hh := congrFun he L.j
  simp [residual,unitI,L.ne.symm] at hh
  exact L.pj.ne' hh

lemma separates (hr : reducedExp A) : ∃ u : X → ℝ, proj u L.a = 0 ∧ u L.i ≠ 0 ∧
    ∀ z, proj u (L.t z) ≠ 0 := by
  let S := insert (L.residual L.unitI) (univ.image (fun z => L.residual (L.t z)))
  obtain ⟨v,hv⟩ := separate_at S 0
  have hh (x : X → ℝ) (hx : L.residual x ∈ S) (hn : L.residual x ≠ 0) :
      proj (L.centered v) x ≠ 0 := by
    rw [center_proj]
    simpa [proj] using hv _ hx hn
  refine ⟨L.centered v,?_,?_,fun z => hh _ (mem_insert_of_mem
    (mem_image_of_mem _ (mem_univ z))) (L.residual_ne hr z)⟩
  · rw [center_proj]
    simp [proj,residual]
  · simpa [proj,unitI] using hh _ (mem_insert_self _ _) L.unit_ne

lemma small_split (u : X → ℝ) (ht : ∀ z, proj u (L.t z) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ z, |ε * (u L.i * L.t z L.i)| ≤ |proj u (L.t z)| := by
  let r := fun z => |proj u (L.t z)| / (1 + |u L.i * L.t z L.i|)
  obtain ⟨ε,hε,h⟩ := small_pos (insert 1 (univ.image r))
  refine ⟨ε,hε,h 1 (mem_insert_self _ _) one_pos,fun z => ?_⟩
  have hp : 0 < 1 + |u L.i * L.t z L.i| := by positivity
  have hl := (lt_div_iff₀ hp).mp (h (r z) (mem_insert_of_mem
    (mem_image_of_mem _ (mem_univ _))) (div_pos (abs_pos.mpr (ht z)) hp))
  rw [abs_mul,abs_of_pos hε]
  linarith

end Info.Rank.Exchange
