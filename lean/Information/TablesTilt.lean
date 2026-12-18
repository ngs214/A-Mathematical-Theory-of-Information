import Information.TablesLevel
noncomputable section
open Finset Real
open scoped Classical
namespace Info.Tables.RegularFaces
variable {X Y U Z : Type} [Fintype Y] [Fintype U]

def conditional (p : Law Y) (f : Y → U) (hp : ∀ u, 0 < (p.map f).p u) : Channel U Y :=
  fun u =>
    ⟨fun y => (if f y = u then p.p y else 0) / (p.map f).p u,
      fun y => div_nonneg (by split <;> simp [p.nonneg]) (hp u).le,
      by rw [← sum_div];exact div_self (hp u).ne'⟩

theorem marginal_tilt (p : Law Y) (f : Y → U) (g : U → ℝ) (P : Law Y)
    (he : ∀ y, P.p y = p.p y * g (f y)) (u : U) :
    (P.map f).p u = (p.map f).p u * g u := by
  rw [Law.map,Law.map,sum_mul]
  refine sum_congr rfl fun y _ => ?_
  by_cases k : f y = u
  · simp [k,he y]
  simp [k]

theorem projection (p : Law Y) (f : Y → U) (hp : ∀ u, 0 < (p.map f).p u)
    (S : Set X) (K : Channel X Y) (L : Channel X U) (g : X → U → ℝ)
    (h1 : ∀ x ∈ S, ∀ y, (K x).p y = p.p y * g x (f y))
    (h2 : ∀ x ∈ S, ∀ u, (L x).p u = (p.map f).p u * g x u) :
    Equivalent S K L := by
  constructor
  · refine ⟨fun y => Law.pure (f y),fun x hx u => ?_⟩
    rw [h2 x hx,← marginal_tilt p f (g x) (K x) (h1 x hx)]
    simp [Law.map,Law.pure,mul_ite]
  refine ⟨conditional p f hp,fun x hx y => ?_⟩
  rw [sum_eq_single (f y)]
  · simp only [h1 x hx y,h2 x hx,conditional,if_true]
    have := hp (f y)
    field_simp
    ring
  · intro u _ hu
    simp [conditional,Ne.symm hu]
  simp

variable [Fintype X] {S : Z → Set X} {d : ℕ} [NeZero d] (H : RegularFaces S d)
variable {r : ℝ} (hr : 0 < r) {i j : Z} {D : Set X}

theorem marginal {i : Z} (hi : D ⊆ S i) {x : X} (hx : x ∈ D) (t : H.Answer (S i)) :
    (H.channel hr i x).p t = (H.uniform i).p t *
      (r^(level ((H.report hi t).val x)).val / priceMean d r) := by
  simp [H.row hr (hi hx),report,hx,mul_div_assoc]

theorem projected (hi : D ⊆ S i) {x : X} (hx : x ∈ D) (u : H.Answer D) :
    ((H.channel hr i x).map (H.report hi)).p u =
      (1 / Fintype.card (H.Answer D)) * (r^(level (u.val x)).val / priceMean d r) := by
  rw [marginal_tilt _ _ (fun t => r^(level (t.val x)).val / priceMean d r) _ (H.marginal hr hi hx),
    H.uniform_overlap hi]

theorem sufficient (hi : D ⊆ S i) (hj : D ⊆ S j) :
    Equivalent D (H.channel hr i) (fun x => (H.channel hr j x).map (H.report hj)) := by
  have hp (u : H.Answer D) : 0 < ((H.uniform i).map (H.report hi)).p u := by
    haveI : Nonempty (H.Answer D) := ⟨u⟩
    rw [H.uniform_overlap hi]
    positivity
  refine projection _ _ hp D _ _ (fun x u => r^(level (u.val x)).val / priceMean d r)
    (fun _ hx => H.marginal hr hi hx) ?_
  intro x hx u
  rw [H.uniform_overlap hi]
  exact H.projected hr hj hx u

theorem overlapping (i j : Z) :
    Equivalent (S i ∩ S j) (H.channel hr i) (H.channel hr j) := by
  have hi : S i ∩ S j ⊆ S i := Set.inter_subset_left
  have hj : S i ∩ S j ⊆ S j := Set.inter_subset_right
  have a := H.sufficient hr hi hj
  have b := H.sufficient hr hj hj
  exact ⟨a.1.trans b.2,b.1.trans a.2⟩

end Info.Tables.RegularFaces
