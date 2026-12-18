import Information.ScaleErase

/-! Cancellation with a binary label, operations.tex:298–347. -/
noncomputable section
open Finset
open scoped Classical
namespace Info.Scale
variable {R : Type} [Fintype R] {A B : Chan}

theorem through_avg (p : Law R) (e : R → B.X → A.X) (d : R → A.Y → B.Y)
    (h : ∀ x y, (B.W x).p y = ∑ r, p.p r * ((A.W (e r x)).map (d r)).p y)
    (x : B.X) (g : B.Y → ℝ) : avg (B.W x) g = avg p (fun r => avg (A.W (e r x)) (g ∘ d r)) := by
  simp only [avg,h,sum_mul,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => by rw [← mul_sum,push_avg]; rfl

theorem from_avg (p : Law R) (e : R → B.X → A.X) (d : R → A.Y → B.Y)
    (h : ∀ x g, avg (B.W x) g = avg p (fun r => avg (A.W (e r x)) (g ∘ d r))) : B ≤ A := by
  refine ⟨R,inferInstance,p,e,d,fun x y => ?_⟩
  simpa [avg,Function.comp,Law.map,mul_ite] using h x (fun z => if z = y then 1 else 0)

theorem tag_mono (n : ℕ+) {A B : Chan} (h : B ≤ A) : tag B n ≤ tag A n := by
  obtain ⟨R,fr,p,e,d,hr⟩ := h
  refine from_avg p (fun r x => (e r x.1,x.2)) (fun r y => (d r y.1,y.2)) ?_
  rintro ⟨x,i⟩ g
  rw [tag_eval, through_avg (A:=A) (B:=B) p e d hr]
  apply avg_congr
  intro t _
  exact (tag_eval A n (e t x) i (g ∘ fun y => (d t y.1,y.2))).symm

theorem intersects (ha : ¬ J 2 ≤ A) (i j : A.X) :
    ∃ y, 0 < (A.W i).p y ∧ 0 < (A.W j).p y := by
  by_contra! h
  have he : i ≠ j := by
    rintro rfl
    obtain ⟨y,hy⟩ := positive (A.W i)
    exact (not_le_of_gt hy) (h y hy)
  have hs : Sep A {i,j} := by
    intro x hx z hz y hy hu
    simp only [mem_insert,mem_singleton] at hx hz
    rcases hx with rfl|rfl <;> rcases hz with rfl|rfl
    · rfl
    · exact ((not_le_of_gt hu) (h y hy)).elim
    · exact ((not_le_of_gt hy) (h y hu)).elim
    · rfl
  have hg := best_ge hs
  rw [card_pair he] at hg
  exact ha ((lower_iff _ _).mpr hg)

theorem tag_support {A : Chan} {i : A.X} {j : Fin (2:ℕ+)} {y : A.Y}
    (h : 0 < (A.W i).p y) : 0 < ((tag A 2).W (i,j)).p (y,j) := by
  rw [tag_law]
  simpa [idChan,Law.pure] using h

theorem tag_correct {A : Chan} {i : A.X} {j : Fin (2:ℕ+)} {y : (tag A 2).Y}
    (h : 0 < ((tag A 2).W (i,j)).p y) : y.2 = j := by
  obtain ⟨z,k⟩ := y
  by_contra he
  rw [tag_law] at h
  simp [idChan,Law.pure,Ne.symm (show k ≠ j from he)] at h

theorem bit_cancel (h : tag B 2 ≤ tag A 2) (ha : ¬ J 2 ≤ A) : B ≤ A := by
  obtain ⟨R,fr,p,e,d,hr⟩ := h
  let b : B.X := Classical.choice B.nx
  have sep (r : R) (hp : 0 < p.p r) (x : B.X) : (e r (x,0)).2 ≠ (e r (b,1)).2 := by
    intro he
    obtain ⟨y,hy,hy'⟩ := intersects ha (e r (x,0)).1 (e r (b,1)).1
    let z : (tag A 2).Y := (y,(e r (x,0)).2)
    have hx : 0 < ((tag A 2).W (e r (x,0))).p z := tag_support hy
    have hb : 0 < ((tag A 2).W (e r (b,1))).p z := by
      unfold z
      rw [he]
      exact tag_support hy'
    have h0 := tag_correct (sim_support (A:=tag B 2) (B:=tag A 2) p e d hr hp (x:=(x,0)) hx)
    have h1 := tag_correct (sim_support (A:=tag B 2) (B:=tag A 2) p e d hr hp (x:=(b,1)) hb)
    exact (by decide : (0 : Fin 2) ≠ 1) (h0.symm.trans h1)
  have same (r : R) (hp : 0 < p.p r) (x : B.X) : (e r (x,0)).2 = (e r (b,0)).2 := by
    have ht : ∀ i j k : Fin 2, i ≠ k → j ≠ k → i = j := by decide
    exact ht _ _ _ (sep r hp x) (sep r hp b)
  refine from_avg p (fun r x => (e r (x,0)).1) (fun r y => (d r (y,(e r (b,0)).2)).1) ?_
  intro x g
  have ht := through_avg (A:=tag A 2) (B:=tag B 2) p e d hr (x,0) (g ∘ Prod.fst)
  rw [tag_eval] at ht
  refine ht.trans (avg_congr p ?_)
  intro r hp
  have htag := tag_eval A 2 (e r (x,0)).1 (e r (x,0)).2 ((g ∘ Prod.fst) ∘ d r)
  apply htag.trans
  rw [same r hp x]
  rfl

theorem effective_iff (X : Chan) : tag E 2 ≤ tag X 2 ↔ E ≤ X ∨ J 2 ≤ X := by
  constructor
  · intro h
    by_cases hh : J 2 ≤ X
    · exact Or.inr hh
    · exact Or.inl (bit_cancel h hh)
  · rintro (h|h)
    · exact tag_mono _ h
    · refine borrow_E.trans (le_trans ?_ (tag_mono 2 h))
      rw [lower_iff]
      change 4 ≤ (a (tag (J 2) 2)).val
      rw [a_tag,a_ref]
      decide

def sufficient (X : Chan) := tag E 2 ≤ tag X 2
def minimal (X : Chan) := sufficient X ∧ ∀ Y, sufficient Y → Y ≤ X → X ≤ Y
def least (X : Chan) := sufficient X ∧ ∀ Y, sufficient Y → X ≤ Y
def equiv (A B : Chan) := A ≤ B ∧ B ≤ A

theorem not_E_two : ¬ J 2 ≤ E := by rw [lower_iff,a_E]; decide

theorem min_iff (X : Chan) : minimal X ↔ equiv X E ∨ equiv X (J 2) := by
  have e : sufficient E := le_rfl
  have j : sufficient (J 2) := (effective_iff _).mpr (Or.inr le_rfl)
  constructor
  · rintro ⟨h,hm⟩
    rcases (effective_iff X).mp h with he|hj
    · exact Or.inl ⟨hm _ e he,he⟩
    · exact Or.inr ⟨hm _ j hj,hj⟩
  · rintro (⟨he,h'⟩|⟨hj,h'⟩)
    · refine ⟨(effective_iff X).mpr (Or.inl h'),fun Y hY hy => ?_⟩
      rcases (effective_iff Y).mp hY with h|h
      · exact he.trans h
      · exact (not_E_two (h.trans (hy.trans he))).elim
    · refine ⟨(effective_iff X).mpr (Or.inr h'),fun Y hY hy => ?_⟩
      rcases (effective_iff Y).mp hY with h|h
      · exact (not_two_E (h.trans (hy.trans hj))).elim
      · exact hj.trans h

theorem two_minimal :
    {X | sufficient X} = Set.Ici E ∪ Set.Ici (J 2) ∧
    ¬ E ≤ J 2 ∧ ¬ J 2 ≤ E ∧
    (∀ X, minimal X ↔ equiv X E ∨ equiv X (J 2)) ∧ ¬ ∃ X, least X := by
  refine ⟨Set.ext effective_iff, not_two_E, not_E_two, min_iff, ?_⟩
  rintro ⟨X,h,hl⟩
  rcases (effective_iff _).mp h with e|j
  · exact not_two_E (e.trans (hl _ ((effective_iff _).mpr (Or.inr le_rfl))))
  · exact not_E_two (j.trans (hl E le_rfl))

end Info.Scale
