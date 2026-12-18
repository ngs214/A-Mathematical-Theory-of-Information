import Information.Concentration

noncomputable section
open Filter Topology
open scoped Classical
namespace Info.Scale

structure Domain where
  members : Set SeriesChan
  contains_ref : ∀ R, 0 ≤ R → ref R ∈ members
  finite_sim : ∀ A ∈ members, Csim A ≠ ⊤

namespace Domain
variable (D : Domain)
structure Obj (D : Domain) where
  A : SeriesChan
  mem : A ∈ D.members
instance : Preorder D.Obj where
  le x y := First y.A x.A
  le_refl x := first_refl _
  le_trans _ _ _ h k := k.trans h

abbrev Scalar := {r : ℝ // 0 ≤ r}
def basic (r : Scalar) : D.Obj := ⟨ref r.val,D.contains_ref _ r.property⟩
def low (x : D.Obj) := (Ctx x.A).toReal
def high (x : D.Obj) := (Csim x.A).toReal

theorem lo (x : D.Obj) : (D.low x : EReal) = Ctx x.A :=
  EReal.coe_toReal (ne_top_of_le_ne_top (D.finite_sim _ x.mem) (rates_order _))
    (ne_bot_of_le_ne_bot (by simp : (0:EReal) ≠ ⊥) (ctx_nonnegative _))
theorem hi (x : D.Obj) : (D.high x : EReal) = Csim x.A :=
  EReal.coe_toReal (D.finite_sim _ x.mem)
    (ne_bot_of_le_ne_bot (by simp : (0:EReal) ≠ ⊥) (csim_nonnegative _))

def l (x : D.Obj) : Scalar := ⟨D.low x,EReal.toReal_nonneg (ctx_nonnegative _)⟩
def u (x : D.Obj) : Scalar := ⟨D.high x,EReal.toReal_nonneg (csim_nonnegative _)⟩

theorem fromRef (x : D.Obj) (r : Scalar) : D.basic r ≤ x ↔ r.val ≤ D.low x := by
  rw [← EReal.coe_le_coe_iff,D.lo]
  exact (rate_references _ r.property).1
theorem toRef (x : D.Obj) (r : Scalar) : x ≤ D.basic r ↔ D.high x ≤ r.val := by
  rw [← EReal.coe_le_coe_iff,D.hi]
  exact (rate_references _ r.property).2

def rulers : Ref D.Obj Scalar where
  J := D.basic
  t := Subtype.val
  ord i j := ref_order j.property i.property
  below x := ⟨D.l x,(D.fromRef x _).mpr le_rfl⟩
  above x := ⟨D.u x,(D.toRef x _).mpr le_rfl⟩

theorem low_eq (x : D.Obj) : D.rulers.low x = D.low x := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨D.l x,(D.fromRef x _).mpr le_rfl,rfl⟩,?_⟩
  rintro _ ⟨r,hr,rfl⟩
  exact (D.fromRef x r).mp hr
theorem high_eq (x : D.Obj) : D.rulers.high x = D.high x := by
  apply IsLeast.csInf_eq
  refine ⟨⟨D.u x,(D.toRef x _).mpr le_rfl,rfl⟩,?_⟩
  rintro _ ⟨r,hr,rfl⟩
  exact (D.toRef x r).mp hr

theorem interval (x : D.Obj) :
    {v | ∃ g, D.rulers.Cal g ∧ g x = v} = Set.Icc (D.low x) (D.high x) := by
  rw [D.rulers.interval,D.low_eq,D.high_eq]

theorem item (x : D.Obj) :
    (D.rulers.Compares x ↔ D.low x = D.high x) ∧
    (D.rulers.Agrees x ↔ D.low x = D.high x) ∧
    (D.rulers.Equivalent x ↔ D.low x = D.high x) := by
  rw [← D.low_eq,← D.high_eq]
  apply D.rulers.criterion
  · exact ⟨⟨D.l x,(D.fromRef x _).mpr le_rfl,(D.low_eq x).symm⟩,
      ⟨D.u x,(D.toRef x _).mpr le_rfl,(D.high_eq x).symm⟩⟩
  · intro h
    obtain ⟨r,hl,hu⟩ := exists_between h
    rw [D.low_eq] at hl
    exact ⟨⟨r,((D.l x).property).trans hl.le⟩,(D.low_eq x).trans_lt hl,hu⟩

def Complete (f : D.Obj → ℝ) := ∀ x y, x ≤ y ↔ f x ≤ f y

theorem class_iff : (∀ x, D.rulers.Equivalent x) ↔ reversibleClass D.members := by
  constructor
  · intro h A ha
    obtain ⟨r,h₁,h₂⟩ := h ⟨A,ha⟩
    exact ⟨r.val,r.property,h₁,h₂⟩
  · intro h x
    obtain ⟨r,hr,h₁,h₂⟩ := h _ x.mem
    exact ⟨⟨r,hr⟩,h₁,h₂⟩

theorem complete_low (h : ∀ x, D.low x = D.high x) :
    D.Complete D.low ∧ D.rulers.Cal D.low := by
  have he : D.rulers.low = D.low := funext (D.low_eq)
  have hc := D.rulers.low_cal
  rw [he] at hc
  refine ⟨fun x y => ⟨fun e => hc.1 e,fun e => ?_⟩,hc⟩
  exact ((D.toRef x (D.l y)).mpr ((h x).ge.trans e)).trans
    ((D.fromRef y _).mpr le_rfl)

theorem scalar_first :
    ((∃ f, D.Complete f) ↔ ∀ x, D.rulers.Compares x) ∧
    ((∀ x, D.rulers.Compares x) ↔ ∀ x, D.low x = D.high x) ∧
    ((∀ x, D.low x = D.high x) ↔ reversibleClass D.members) ∧
    (reversibleClass D.members ↔ ∀ x, D.rulers.Agrees x) ∧
    (reversibleClass D.members → D.Complete D.low ∧ D.rulers.Cal D.low ∧
      ∀ f, D.rulers.Cal f → f = D.low) := by
  have b := forall_congr' fun x => (D.item x).1
  have c := (forall_congr' fun x => (D.item x).2.2.symm).trans D.class_iff
  have e := c.symm.trans (forall_congr' fun x => (D.item x).2.1.symm)
  refine ⟨⟨?_,fun h => ⟨_,(D.complete_low (b.mp h)).1⟩⟩,b,c,e,?_⟩
  · rintro ⟨f,h⟩ x r
    exact (le_total (f (D.rulers.J r)) (f x)).imp (h _ _).mpr (h _ _).mpr
  · intro hr
    obtain ⟨hh,hc⟩ := D.complete_low (c.mpr hr)
    exact ⟨hh,hc,fun f hf => funext fun x => e.mp hr x f _ hf hc⟩
end Domain
end Info.Scale
