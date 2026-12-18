import Information.AggBoundary

noncomputable section
open Finset Real
open scoped Classical
namespace Info.Obs

structure Extension where
  sel : ∀ {X : Type} [Fintype X], Law X → Set X
  includes : ∀ {X : Type} [Fintype X] (t : Law X), pos t ⊆ sel t

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def elementary (f : X → Y) := Function.Injective f ∨
  ∃ a b : X, a ≠ b ∧ ∀ x y, f x = f y → x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

/-- A bijective relabelling or the merger of just one pair. -/
def Stable (R : Extension) : Prop :=
  ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (t : Law X) (K : Channel Y Z) (f : X → Y), Function.Surjective f → elementary f →
    transform t (R.sel t) (K ∘ f) = transform (t.map f) (R.sel (t.map f)) K

theorem ext_law (p q : Law X) (h : ∀ i, p.p i = q.p i) : p = q := by
  cases p; cases q
  congr
  exact funext h

theorem Stable.group {R : Extension} (h : Stable R) (t : Law X)
    (K : Channel Y Z) (f : X → Y) (hf : Function.Surjective f) :
    transform t (R.sel t) (K ∘ f) = transform (t.map f) (R.sel (t.map f)) K := by
  suffices ∀ n, ∀ {B : Type} [Fintype B], Fintype.card B = n →
      ∀ (s : Law B) (g : B → Y), Function.Surjective g →
      transform s (R.sel s) (K ∘ g) = transform (s.map g) (R.sel (s.map g)) K from
    this _ rfl t f hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B inst he s g hg
    by_cases hi : Function.Injective g
    · exact h s K g hg (Or.inl hi)
    unfold Function.Injective at hi
    push_neg at hi
    obtain ⟨a,b,hab,ne⟩ := hi
    let T := {x : B // x ≠ a}
    let e : B → T := fun x => if h : x = a then ⟨b,Ne.symm ne⟩ else ⟨x,h⟩
    let q : T → Y := fun t => g t.val
    have hq : q ∘ e = g := by
      funext x
      by_cases k : x = a
      · simp [q,e,k,hab]
      · simp [q,e,k]
    have he' : Function.Surjective e := fun x =>
      ⟨x.val,by simp [e,x.property]⟩
    have hq' : Function.Surjective q := by
      intro y
      obtain ⟨x,hx⟩ := hg y
      exact ⟨e x,(congrFun hq x).trans hx⟩
    have el : elementary e := by
      refine Or.inr ⟨a,b,ne,?_⟩
      intro x y heq
      have k := congrArg Subtype.val heq
      dsimp [e] at k
      split_ifs at k <;> simp_all
    have lt : Fintype.card T < n := by
      rw [← he]
      exact Fintype.card_lt_of_injective_not_surjective (fun t : T => t.val)
        (fun _ _ h => Subtype.ext h) (fun H => by obtain ⟨x,hx⟩ := H a; exact x.property hx)
    have hm : (s.map e).map q = s.map g := by
      apply ext_law
      intro y
      rw [Law.map_map,hq]
    have k := h s (K ∘ q) e he' el
    rw [Function.comp_assoc,hq] at k
    rw [k,ih _ lt rfl _ _ hq',hm]

theorem grouped_product (t : Law X) (K : Channel Y Z) (f : X → Y) (z : Z) :
    ∏ i, (K (f i)).p z ^ t.p i = ∏ j, (K j).p z ^ (t.map f).p j := by
  symm
  calc
    _ = ∏ j, ∏ i, (K j).p z ^ (if f i = j then t.p i else 0) := by
      refine prod_congr rfl fun j _ => ?_
      exact rpow_sum_of_nonneg ((K j).nonneg _) (fun i _ => by split <;> simp [t.nonneg])
    _ = _ := by
      rw [prod_comm]
      refine prod_congr rfl fun i _ => ?_
      rw [prod_eq_single (f i)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp

theorem stable_support (R : Extension) (h : ∀ {X : Type} [Fintype X] (t : Law X), R.sel t = pos t) :
    Stable R := by
  intro X Y Z fX fY fZ t K f _ _
  rw [h,h,on_support,on_support]
  exact sum_congr rfl fun z _ => grouped_product t K f z

theorem stable_all (R : Extension) (h : ∀ {X : Type} [Fintype X] (t : Law X), R.sel t = Set.univ) :
    Stable R := by
  intro X Y Z fX fY fZ t K f hf _
  rw [h,h]
  refine sum_congr rfl fun z _ => ?_
  have e : (∀ i ∈ (Set.univ : Set X), 0 < (K (f i)).p z) ↔
      ∀ j ∈ (Set.univ : Set Y), 0 < (K j).p z := by
    constructor
    · intro a j _
      obtain ⟨i,rfl⟩ := hf j
      exact a i (Set.mem_univ _)
    · exact fun a i _ => a _ (Set.mem_univ _)
  simp only [Function.comp_apply,gated,e,grouped_product t K f z]

end Info.Obs
