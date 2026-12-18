import Information.TablesCompact
import Information.TablesJoin
noncomputable section
open Finset
open scoped Classical
namespace Info.Tables

variable {X Z U V : Type} [Fintype X] [Fintype Z] [Fintype U] [Fintype V]
variable {Y : Z → Type} [∀ z, Fintype (Y z)]

def rows (p : Law (X × Z)) (W : Family X Y) (x : X) : Set (Table Y → ℝ) :=
  stdSimplex ℝ (Table Y) ∩ {v | ∀ z, x ∈ support p z → ∀ y : Y z,
    (W z x).p y = ∑ t, v t * (read Y z t).p y}

theorem constraints_product (p : Law (X × Z)) (W : Family X Y) :
    constraints p W = Set.pi Set.univ (rows p W) := by
  ext r
  exact ⟨fun h x _ => ⟨h.1 x,fun z => h.2 z x⟩,
    fun h => ⟨fun x => (h x (Set.mem_univ x)).1,fun z x => (h x (Set.mem_univ x)).2 z⟩⟩

theorem row_data (p : Law (X × Z)) (W : Family X Y) (x : X) :
    (rows p W x).Nonempty ∧ IsCompact (rows p W x) ∧ Convex ℝ (rows p W x) := by
  obtain ⟨Q,hQ⟩ := feasible_nonempty (support p) W
  refine ⟨⟨(Q x).p,⟨(Q x).nonneg,(Q x).total⟩,fun z => hQ z x⟩,?_,?_⟩
  · apply (isCompact_stdSimplex (Table Y)).inter_right
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun z => isClosed_iInter fun hx => isClosed_iInter fun y => ?_
    exact isClosed_eq continuous_const (continuous_finset_sum _ fun t _ =>
      (continuous_apply t).mul continuous_const)
  · apply (convex_stdSimplex ℝ (Table Y)).inter
    intro a ha b hb s r hs hr hsum z hx y
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_assoc,← mul_sum,
      ← ha z hx y,← hb z hx y]
    rw [← add_mul,hsum,one_mul]

omit [Fintype X] in
theorem least_iff (S : Z → Set X) (W : Family X Y) :
    (∃ (U : Type) (_ : Fintype U) (K : Channel X U), Least S W K) ↔
    ∃ Q, Feasible S W Q ∧ ∀ Q', Feasible S W Q' → ∀ z,
      Supplies (S z) Q (W z) ∧ Supplies (S z) Q' Q := by
  constructor
  · rintro ⟨U,_,K,hk,hl⟩
    obtain ⟨Q,hq,hkq⟩ := reduction.mp hk
    exact ⟨Q,hq,fun Q' hq' z =>
      ⟨hq.common z,(hl _ _ Q' hq'.common z).trans (hkq.mono (Set.subset_univ _))⟩⟩
  · rintro ⟨Q,hq,he⟩
    refine ⟨_,inferInstance,Q,hq.common,?_⟩
    intro V _ K hk z
    obtain ⟨Q',hq',hk'⟩ := reduction.mp hk
    exact (hk'.mono (Set.subset_univ _)).trans (he _ hq' z).2

theorem regeneration_iff {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {K : Channel X U} {W : Channel X V} {D : Channel U V}
    (h : On {x | 0 < p x} K W D) (fallback : Channel V U) :
    score p K = score p W ↔
      ∃ R : Channel V U, ∀ x, 0 < p x → ∀ u v,
        (K x).p u * (D u).p v = (W x).p v * (R v).p u := by
  constructor
  · intro e
    obtain ⟨R,he,_⟩ := reconstruct hp h e fallback
    exact ⟨R,he⟩
  · rintro ⟨R,he⟩
    apply le_antisymm _ (score_mono hp ⟨D,h⟩)
    apply score_mono hp
    refine ⟨R,fun x hx u => ?_⟩
    simp only [← he x hx u,← mul_sum,Law.total,mul_one]

local instance : DecidableEq Bool := Classical.typeDecidableEq _

def twoAnswers : Family Bool (fun _ : Bool => Bool) :=
  fun z x => Law.pure (z && x)

def bothAnswers : Channel Bool (Table (fun _ : Bool => Bool)) :=
  fun x => Law.pure (fun z => z && x)

theorem excessive :
    Feasible (fun _ => Set.univ) twoAnswers bothAnswers ∧
    Least (fun _ => Set.univ) twoAnswers bothAnswers ∧
    ¬ Compatible (fun _ => Set.univ) twoAnswers bothAnswers := by
  have hf : Feasible (fun _ => Set.univ) twoAnswers bothAnswers := by
    intro z x _ y
    rw [sum_eq_single (fun b : Bool => b && x)]
    · simp [twoAnswers,bothAnswers,Law.pure,read]
    · intro t _ ht; simp [bothAnswers,Law.pure,Ne.symm ht]
    · simp
  refine ⟨hf,⟨hf.common,?_⟩,?_⟩
  · intro V inst K h z
    refine (h true).trans ?_
    refine ⟨bothAnswers,fun x _ t => ?_⟩
    simp [twoAnswers,Law.pure,ite_mul]
  · intro h
    obtain ⟨D,hD⟩ := (h false).2
    have he := hD true (Set.mem_univ _) (fun z => z && true)
    have hk := hD false (Set.mem_univ _) (fun z => z && true)
    have ne : (fun z : Bool => z && false) ≠ (fun z : Bool => z && true) := by
      intro e
      have h' := congrFun e true
      contradiction
    simp only [twoAnswers,bothAnswers,Law.pure,Bool.false_and,ite_mul,zero_mul,one_mul,
      sum_ite_eq,mem_univ,if_true,if_neg ne] at he hk
    linarith

end Info.Tables
