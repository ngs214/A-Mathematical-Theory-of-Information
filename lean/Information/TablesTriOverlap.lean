import Information.TablesTriRadius
import Information.TablesPaste

noncomputable section
open Finset
open scoped Classical
namespace Info.Triangle
open Bayes Tables

def S (z : X) := {x | 0 < (A.W x).p z}
theorem mem_S (x z : X) : x ∈ S z ↔ z ≠ x := by
  change (0:ℝ) < (if z = x then 0 else 1/2) ↔ _
  split <;> simp_all

theorem pair_overlap (i j : X) (h : i ≠ j) :
    ∃ x, S i ∩ S j = {x} := by
  have ex : ∃ x : X, i ≠ x ∧ j ≠ x := by
    rcases enum i with rfl|rfl|rfl <;> rcases enum j with rfl|rfl|rfl <;>
      first | contradiction | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩
  obtain ⟨x,hi,hj⟩ := ex
  refine ⟨x,?_⟩
  ext y
  simp only [Set.mem_inter_iff,mem_S,Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy,hy'⟩
    unfold X at *
    omega
  · rintro rfl; exact ⟨hi,hj⟩

theorem singleton_supply (x i j : X) : Supplies {x} (Q i) (Q j) := by
  refine ⟨fun _ => Q j x,?_⟩
  rintro y rfl b
  rw [← sum_mul,Law.total,one_mul]

theorem all_overlaps (i j : X) : Equivalent (S i ∩ S j) (Q i) (Q j) := by
  by_cases h : i = j
  · subst j; exact Equivalent.refl _ _
  obtain ⟨x,hx⟩ := pair_overlap i j h
  rw [hx]
  exact ⟨singleton_supply x i j,singleton_supply x j i⟩

theorem reverse_weights (b : Bool) (x : X) :
    (backwards 2 b).p x = ((D 0).p x + 2 * (D 1).p x) / 3 ∧
    (backwards 0 b).p x = (2 * (D 1).p x + (D 2).p x) / 3 := by
  rcases enum x with rfl|rfl|rfl <;> norm_num [backwards,D,tri,
    show (2:X) ≠ 1 by decide,show (2:X) ≠ 0 by decide,
    show (1:X) ≠ 2 by decide,show (0:X) ≠ 2 by decide]

theorem impossible : ¬ Admits S Q := by
  rintro ⟨U,inst,K,h⟩
  have same (z : X) (hz : z ≠ 1) (x y : X) (hx : z ≠ x) (hy : z ≠ y) :
      ∀ t, (K x).p t = (K y).p t := by
    obtain ⟨D',hd⟩ := (h z).2
    intro t
    rw [hd x ((mem_S _ _).mpr hx),hd y ((mem_S _ _).mpr hy)]
    simp [Q,ans,hz]
  obtain ⟨D',hd⟩ := (h 1).1
  have ha := hd 0 ((mem_S _ _).mpr (by decide)) false
  have hb := hd 2 ((mem_S _ _).mpr (by decide)) false
  have he (t : U) : (K 0).p t = (K 2).p t :=
    (same 2 (by decide) 0 1 (by decide) (by decide) t).trans
      (same 0 (by decide) 1 2 (by decide) (by decide) t)
  simp_rw [he] at ha
  have eq := ha.trans hb.symm
  norm_num [Q,ans,Law.pure,show (0:X) ≠ 2 by decide] at eq

end Info.Triangle
