import Information.Classes
noncomputable section
namespace Info.Interchange
universe u v w
variable {X Y Z : Type u} {A B C : Type v}
structure Family (X : Type u) (A : Type v) where
  dist : A → Type w
  run : ∀ a, X → dist a

variable (F : Family.{u,v,w} X A) (G : Family.{u,v,w} Y B) (H : Family.{u,v,w} Z C)
def record (x : X) := fun a => F.run a x
abbrev Classes := Set.range (record F)
def Q (x : X) : Classes F := ⟨record F x,x,rfl⟩

theorem exact_class (x y : X) : Q F x = Q F y ↔ ∀ a, F.run a x = F.run a y :=
  ⟨fun h => congrFun (congrArg Subtype.val h), fun h => Subtype.ext (funext h)⟩

theorem minimal (T : X → Y) :
    (∀ x y, T x = T y → ∀ a, F.run a x = F.run a y) ↔
    ∃! f : Set.range T → Classes F, ∀ x, f ⟨T x,x,rfl⟩ = Q F x := by
  constructor
  · intro h
    let f : Set.range T → Classes F := fun y => Q F y.property.choose
    have fe : ∀ x, f ⟨T x,x,rfl⟩ = Q F x := fun x => (exact_class F _ x).mpr
      (h _ x (Exists.choose_spec (show T x ∈ Set.range T from ⟨x,rfl⟩)))
    refine ⟨f,fe,?_⟩
    rintro g hg
    funext y
    obtain ⟨_,x,rfl⟩ := y
    exact (hg x).trans (fe x).symm
  rintro ⟨f,fe,_⟩ x y he
  apply (exact_class F _ _).mp
  rw [← fe x,← fe y]
  exact congrArg f (Subtype.ext he)

def Closed (h : X → Y) :=
  ∀ b, ∃ a, ∃ e : F.dist a = G.dist b, ∀ x, cast e (F.run a x) = G.run b (h x)

theorem recursive (h : X → Y) (hc : Closed F G h) :
    ∃! k : Classes F → Classes G, Q G ∘ h = k ∘ Q F := by
  let k : Classes F → Classes G := fun t => Q G (h t.property.choose)
  have hk : Q G ∘ h = k ∘ Q F := by
    funext x
    apply (exact_class G _ _).mpr
    intro b
    obtain ⟨a,e,ea⟩ := hc b
    rw [← ea,← ea]
    exact congrArg (cast e) (congrFun (Q F x).property.choose_spec a).symm
  refine ⟨k,hk,fun g hg => ?_⟩
  funext y
  obtain ⟨_,x,rfl⟩ := y
  exact (congrFun hg x).symm.trans (congrFun hk x)

variable {X A : Type}
def finite (D : Obs.Family X A) : Family.{0,0,0} X A :=
  ⟨fun a => @Law (D.alphabet a) (D.fin a), D.run⟩

theorem specializes (D : Obs.Family X A) (x y : X) :
    Q (finite D) x = Q (finite D) y ↔ Obs.Q D x = Obs.Q D y :=
  (exact_class _ _ _).trans (Obs.determines D x y).symm
end Info.Interchange
