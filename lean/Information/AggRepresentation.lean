import Information.AggFactor
noncomputable section
open Finset Real
open scoped Classical
namespace Info.Obs
open Bayes

variable {X : Type} [Fintype X] [Nonempty X] {F : Exp X → ℝ}
variable {a : Col X}

theorem Score.factorize (h : Score F) (ha : NN a) :
    H F (ray a) = ∏ i, factor F i (a i) := by
  have k : ∀ s : Finset X, NN (∏ i ∈ s, axis i (a i)) ∧
      H F (ray (∏ i ∈ s, axis i (a i))) = ∏ i ∈ s, factor F i (a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h.H_unit, NN]
    | @insert i s hi ih =>
      have e := axis_nn i (ha i)
      rw [prod_insert hi,prod_insert hi,h.ray_mul e ih.1,ih.2]
      exact ⟨e.mul ih.1,rfl⟩
  have e : (∏ i, axis i (a i)) = a := by
    funext j
    rw [prod_apply,prod_eq_single j]
    · simp [axis]
    · intro i _ hi; simp [axis,hi]
    · simp
  simpa only [e] using (k univ).2

theorem Score.weights (h : Score F) : ∑ i, weight F i = 1 := by
  have he : (2:ℝ) • (1:Col X) = fun _ => (2:ℝ) := by funext i; simp
  have hh := h.factorize (a := fun _ => 2) (fun _ => by norm_num)
  have eh : ray (fun _ : X => (2:ℝ)) = (2:ℝ) • ray (1:Col X) := by
    rw [← ray_scale (by norm_num : (0:ℝ)≤2),he]
  rw [eh,h.H_smul valid_unit (by norm_num),h.H_unit,mul_one] at hh
  simp_rw [fun i => h.factor_power i (show (0:ℝ)<2 by norm_num)] at hh
  rw [← rpow_sum_of_pos (by norm_num)] at hh
  have k := congrArg (logb 2) hh
  rw [logb_rpow (by norm_num) (by norm_num)] at k
  exact k.symm.trans (logb_self_eq_one (by norm_num))

theorem Score.two (h : Score F) : (guardSet F).Nontrivial := by
  obtain ⟨x, hx⟩ : ∃ x, x ∈ guardSet F := by
    by_contra! he
    have k := h.weights
    simp [fun i => (h.guard (he i)).1] at k
  by_contra hne
  have eh : ∀ i : X, factor F i (atom x i) = 1 := by
    intro i
    by_cases hi : x = i
    · simpa only [atom,if_pos hi] using h.factor_one i
    · have hh : i ∉ guardSet F := fun k => hne ⟨x,hx,i,k,hi⟩
      simpa only [atom,if_neg hi] using (h.guard hh).2
  have ha : NN (atom x) := by intro i; unfold atom; split <;> simp
  have k := h.factorize ha
  have e : ray (atom x) = 0 := funext fun f => f.disclose x
  simp [e,h.H_zero,eh] at k

def Score.param (h : Score F) : Param X where
  t := ⟨weight F,h.weight_nn,h.weights⟩
  states := guardSet F
  contains := by
    intro i hi
    by_contra hn
    exact (show 0 < weight F i from hi).ne (h.guard hn).1.symm
  two := h.two

theorem Score.ray_formula (h : Score F) (ha : NN a) :
    H F (ray a) = gated h.param.t h.param.states a := by
  rw [h.factorize ha,gated]
  split
  · next hp =>
    refine prod_congr rfl fun i _ => ?_
    change factor F i (a i) = a i ^ weight F i
    rcases (ha i).eq_or_lt with e|e
    · have k := h.guard (i := i) fun hi => (hp i hi).ne e
      rw [← e,k.1,k.2,rpow_zero]
    exact h.factor_power i e
  · next hp =>
    push_neg at hp
    obtain ⟨i,hi,he⟩ := hp
    apply prod_eq_zero (mem_univ i)
    rw [le_antisymm he (ha i)]
    exact hi

theorem Local.representation {q : ℝ} {hq : q ∈ Set.Icc (0:ℝ) 1}
    (d : Local F q hq) (h : Score F) (h₀ : 0 < q) (h₁ : q < 1) :
    ∃! p, represents F p := by
  have he : represents F h.param := by
    funext P
    rw [d.columns h h₀ h₁]
    exact sum_congr rfl fun y _ => h.ray_formula (col_nn P y)
  exact ⟨_,he,fun _ hp => param_unique hp he⟩

end Info.Obs
