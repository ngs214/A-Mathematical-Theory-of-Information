import Information.TablesLoss

noncomputable section
open Finset
open scoped Classical
namespace Info.Tables

variable {X U V B : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype B]
variable {L R S : Set X} {K : Channel X U} {W : Channel X V}

omit [Fintype X] in
theorem Equivalent.trans {T : Channel X B} (h : Equivalent S K W)
    (k : Equivalent S W T) : Equivalent S K T := ⟨h.1.trans k.1,k.2.trans h.2⟩

omit [Fintype X] in
theorem Equivalent.symm (h : Equivalent S K W) : Equivalent S W K := ⟨h.2,h.1⟩

omit [Fintype X] in
theorem Equivalent.mono (h : Equivalent S K W) (e : L ⊆ S) : Equivalent L K W :=
  ⟨h.1.mono e,h.2.mono e⟩

omit [Fintype X] in
theorem Equivalent.refl (S : Set X) (K : Channel X U) : Equivalent S K K :=
  ⟨Supplies.refl _ _,Supplies.refl _ _⟩

theorem coupling (h : Equivalent S K W) :
    ∃ (D : Channel U V) (E : Channel V U),
      ∀ x ∈ S, ∀ u v, (K x).p u * (D u).p v = (W x).p v * (E v).p u := by
  let p := fun x => if x ∈ S then (1:ℝ) else 0
  have hp : ∀ x, 0 ≤ p x := fun _ => by unfold p; split <;> norm_num
  have hs : {x | 0 < p x} = S := by ext x; by_cases hx : x ∈ S <;> simp [p,hx]
  rw [← hs] at h
  have he := le_antisymm (score_mono hp h.2) (score_mono hp h.1)
  obtain ⟨⟨D,hD⟩,E,_⟩ := h
  obtain ⟨F,hF,_⟩ := reconstruct hp hD he E
  exact ⟨D,F,fun x hx => hF x (by simp [p,hx])⟩

def linked (p : Law U) (D : Channel U V) : Law (U × V) where
  p t := p.p t.1 * (D t.1).p t.2
  nonneg _ := mul_nonneg (p.nonneg _) (Law.nonneg _ _)
  total := by rw [Fintype.sum_prod_type]; simp [← mul_sum,Law.total]

def reverseLinked (p : Law V) (D : Channel V U) : Law (U × V) where
  p t := p.p t.2 * (D t.2).p t.1
  nonneg _ := mul_nonneg (p.nonneg _) (Law.nonneg _ _)
  total := by rw [Fintype.sum_prod_type,sum_comm]; simp [← mul_sum,Law.total]

omit [Fintype X] in
theorem linked_left (D : Channel U V) (T : Channel X (U × V))
    (h : ∀ x ∈ L, ∀ u v, (T x).p (u,v) = (K x).p u * (D u).p v) :
    Equivalent L T K := by
  constructor
  · refine ⟨fun t => Law.pure t.1,fun x hx u => ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [Law.pure,h x hx,mul_ite,mul_one,mul_zero,← ite_sum_zero,← mul_sum,
      Law.total,sum_ite_eq',mem_univ,if_true]
  · refine ⟨fun u => (Law.pure u).prod (D u),fun x hx t => ?_⟩
    rcases t with ⟨u,v⟩
    simp [Law.prod,Law.pure,mul_ite,ite_mul,h x hx]

omit [Fintype X] in
theorem linked_right (D : Channel V U) (T : Channel X (U × V))
    (h : ∀ x ∈ R, ∀ u v, (T x).p (u,v) = (W x).p v * (D v).p u) :
    Equivalent R T W := by
  constructor
  · refine ⟨fun t => Law.pure t.2,fun x hx v => ?_⟩
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [Law.pure,h x hx,mul_ite,mul_one,mul_zero,← ite_sum_zero,← mul_sum,
      Law.total,sum_ite_eq',mem_univ,if_true]
  · refine ⟨fun v => (D v).prod (Law.pure v),fun x hx t => ?_⟩
    rcases t with ⟨u,v⟩
    simp [Law.prod,Law.pure,mul_ite,ite_mul,h x hx]

theorem paste (h : Equivalent (L ∩ R) K W) :
    ∃ T : Channel X (U × V), Equivalent L T K ∧ Equivalent R T W := by
  obtain ⟨D,E,he⟩ := coupling h
  let T : Channel X (U × V) := fun x =>
    if x ∈ L then linked (K x) D else reverseLinked (W x) E
  refine ⟨T,linked_left D T ?_,linked_right E T ?_⟩
  · intro x hx u v
    simp only [T,if_pos hx,linked]
  · intro x hx u v
    by_cases hl : x ∈ L
    · simp only [T,if_pos hl,linked]
      exact he x ⟨hl,hx⟩ u v
    · simp only [T,if_neg hl,reverseLinked]

end Info.Tables
