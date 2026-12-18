import Information.AggMerge

noncomputable section
open Finset Real
open scoped Classical
namespace Info.Obs

variable {X : Type} [Fintype X]
def zeroWeight : Law Bool := Law.pure false
def lambda (R : Extension) :=
  transform zeroWeight (R.sel zeroWeight) (idChan Bool)

theorem at_zero {R : Extension} (h : Stable R) (t : Law X) (x : X) (hx : t.p x = 0) :
    (if x ∈ R.sel t then (0:ℝ) else 1) = lambda R := by
  obtain ⟨i,hi,ne⟩ := supp_other t x hx
  let f := fun y => decide (y = x)
  have hf : Function.Surjective f := by
    rintro (_|_)
    · exact ⟨i,by simp [f,ne]⟩
    · exact ⟨x,by simp [f]⟩
  have hm : t.map f = zeroWeight := by
    apply ext_law
    intro b
    have hh : (t.map f).p true = 0 := by
      simp [Law.map,f,hx]
    cases b
    · have he := (t.map f).total
      rw [Fintype.sum_bool,hh,zero_add] at he
      simpa [zeroWeight,Law.pure] using he
    · simpa [zeroWeight,Law.pure] using hh
  have he : (probe x 0 le_rfl zero_le_one).W = idChan Bool ∘ f := by
    funext y
    apply ext_law
    intro b
    by_cases e : y = x <;> cases b <;> simp [probe,idChan,Law.pure,f,e]
  have hk := h.group t (idChan Bool) f hf
  rw [hm,← he] at hk
  exact (probe_zero t (R.includes t) x ⟨i,R.includes _ hi,ne⟩).symm.trans hk

theorem boundary_choice (R : Extension) : Stable R ↔
    (∀ {X : Type} [Fintype X] (t : Law X), R.sel t = pos t) ∨
    (∀ {X : Type} [Fintype X] (t : Law X), R.sel t = Set.univ) := by
  constructor
  · intro h
    by_cases k : lambda R = 0
    · right
      intro X inst t
      apply Set.eq_univ_iff_forall.mpr
      intro x
      by_contra hx
      have hz := le_antisymm (le_of_not_gt (fun e => hx (R.includes t (show x ∈ pos t from e))))
        (t.nonneg x)
      have he := at_zero h t x hz
      rw [if_neg hx,k] at he
      exact one_ne_zero he
    · left
      intro X inst t
      apply Set.Subset.antisymm _ (R.includes t)
      intro x hx
      by_contra hn
      have he := at_zero h t x (le_antisymm (le_of_not_gt hn) (t.nonneg x))
      rw [if_pos hx] at he
      exact k he.symm
  · rintro (h|h)
    · exact stable_support R h
    · exact stable_all R h

end Info.Obs
