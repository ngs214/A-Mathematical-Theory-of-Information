import Information.Four
import Information.Draws

/-! The announced color is guaranteed present in the pair. Correctness
    requires naming that exact point, including for mixed pairs. -/
noncomputable section
namespace Info.Rank.Colors
open Finset
open scoped Classical

def valid (x : Pair4) (c : Fin 2) (y : Point) := y ∈ x.val ∧ whichHalf y = c
def present (x : Pair4) (c : Fin 2) := ∃ y, valid x c y
def decode (c b : Fin 2) : Point := ⟨2*c.val+b.val,by omega⟩
def encode (x : Pair4) (c : Fin 2) : Fin 2 := if decode c 0 ∈ x.val then 0 else 1

theorem informed : ∀ (x : Pair4) (c : Fin 2), present x c → valid x c (decode c (encode x c)) := by
  unfold present valid
  decide

def mixed (i j : Fin 2) : Pair4 :=
  ⟨{decode 0 i,decode 1 j},by revert i j;decide⟩

theorem mixed_live : ∀ (i j c : Fin 2), present (mixed i j) c := by
  unfold present valid
  decide

theorem mixed_red : ∀ (i j : Fin 2) (y : Point), valid (mixed i j) 0 y → y = decode 0 i := by
  unfold valid
  decide

theorem mixed_blue : ∀ (i j : Fin 2) (y : Point), valid (mixed i j) 1 y → y = decode 1 j := by
  unfold valid
  decide

theorem late_failure (e : Pair4 → Fin 2) (d : Fin 2 → Fin 2 → Point) :
    ∃ x c, present x c ∧ ¬ valid x c (d (e x) c) := by
  by_contra! h
  have red (i j) : d (e (mixed i j)) 0 = decode 0 i :=
    mixed_red i j _ (h _ _ (mixed_live i j 0))
  have blue (i j) : d (e (mixed i j)) 1 = decode 1 j :=
    mixed_blue i j _ (h _ _ (mixed_live i j 1))
  have eq : e (mixed 0 0) = e (mixed 0 1) := by
    have ne (j) : e (mixed 0 j) ≠ e (mixed 1 0) := by
      intro he
      have hh := red 0 j
      rw [he,red] at hh
      exact (by decide : decode 0 1 ≠ decode 0 0) hh
    have h₁ := ne 0
    have h₂ := ne 1
    omega
  have hh := blue 0 0
  rw [eq,blue] at hh
  exact (by decide : decode 1 1 ≠ decode 1 0) hh

theorem random_failure {R : Type} [Fintype R] (p : Info.Law R)
    (e : R → Pair4 → Fin 2) (d : R → Fin 2 → Fin 2 → Point) :
    ∃ x c, present x c ∧
      (∑ r, if valid x c (d r (e r x) c) then p.p r else 0) < 1 := by
  have hpos : ∃ r, 0 < p.p r := by
    by_contra! h
    have hsum := sum_nonpos (s:=univ) (fun r _ => h r)
    rw [p.total] at hsum
    exact one_pos.not_le hsum
  obtain ⟨r,hr⟩ := hpos
  obtain ⟨x,c,hc,hf⟩ := late_failure (e r) (d r)
  refine ⟨x,c,hc,?_⟩
  rw [← p.total]
  exact sum_lt_sum (fun s _ => by split;exact le_rfl;exact p.nonneg _)
    ⟨r,mem_univ _,by rw [if_neg hf];exact hr⟩

open MeasureTheory

/-- A random protocol, including unbounded randomness, can be grouped
    by its two finite decision tables. -/
abbrev Tables := (Pair4 → Fin 2) × (Fin 2 → Fin 2 → Point)

theorem any_randomness {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r : Ω → Tables) (hm : ∀ i, MeasurableSet {w | r w = i}) :
    ∃ x c, present x c ∧
      μ.real {w | valid x c ((r w).2 ((r w).1 x) c)} < 1 := by
  obtain ⟨x,c,hx,h⟩ := random_failure (drawLaw μ r hm) Prod.fst Prod.snd
  refine ⟨x,c,hx,?_⟩
  let E := fun i : Tables => valid x c (i.2 (i.1 x) c)
  have he : {w | E (r w)} = ⋃ i, {w | r w = i ∧ E i} := by ext; simp
  have hu (i : Tables) : {w | r w = i ∧ E i} =
      if E i then {w | r w = i} else ∅ := by by_cases hi : E i <;> simp [hi]
  have ha : Pairwise (Function.onFun Disjoint (fun i : Tables => {w | r w = i ∧ E i})) :=
    fun _ _ hn => Set.disjoint_left.mpr fun _ ha hb => hn (ha.1.symm.trans hb.1)
  have hb (i : Tables) : MeasurableSet {w | r w = i ∧ E i} := by
    rw [hu]
    split
    exact hm i
    exact MeasurableSet.empty
  change μ.real {w | E (r w)} < 1
  rw [he,Measure.real_def,measure_iUnion ha hb,tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  refine lt_of_eq_of_lt (sum_congr rfl fun i _ => ?_) h
  rw [hu]
  by_cases h' : E i
  · rw [if_pos h',if_pos (show valid x c (i.2 (i.1 x) c) from h')]
    rfl
  simp [E] at h'
  simp [E,h']

end Info.Rank.Colors
