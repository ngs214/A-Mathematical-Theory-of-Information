import Information.Basic

namespace Info
namespace Obs
variable {X Y Z A B C : Type}

/-- D1. A continuation packages its answer alphabet and output law.
The entire visible answer is the point of the alphabet. -/
structure Family (X : Type) (A : Type) where
  alphabet : A → Type
  fin : ∀ a, Fintype (alphabet a)
  run : ∀ a, X → @Law (alphabet a) (fin a)

def same (D : Family X A) (x y : X) := ∀ a, D.run a x = D.run a y

def classes (D : Family X A) : Setoid X where
  r := same D
  iseqv := ⟨fun _ _ => rfl, fun h a => (h a).symm, fun h g a => (h a).trans (g a)⟩

abbrev Record (D : Family X A) := Quotient (classes D)
def Q (D : Family X A) : X → Record D := Quotient.mk (classes D)

theorem determines (D : Family X A) (x y : X) : Q D x = Q D y ↔ same D x y :=
  ⟨Quotient.exact, fun h => @Quotient.sound X (classes D) x y h⟩

def sufficient (D : Family X A) (T : X → Y) :=
  ∀ x y, T x = T y → same D x y

theorem minimal (D : Family X A) (T : X → Y) :
    sufficient D (Q D) ∧
    (sufficient D T ↔ ∃! f : Set.range T → Record D, ∀ x, f ⟨T x, x, rfl⟩ = Q D x) := by
  refine ⟨fun x y => (determines D x y).mp, ?_, ?_⟩
  · intro h
    let f (u : Set.range T) := Q D u.property.choose
    have hf : ∀ x, f ⟨T x,x,rfl⟩ = Q D x := fun x =>
      (determines D _ _).mpr (h _ x (Exists.choose_spec (show T x ∈ Set.range T from ⟨x,rfl⟩)))
    refine ⟨f,hf,fun g hg => ?_⟩
    funext u
    obtain ⟨_, x, rfl⟩ := u
    exact (hg x).trans (hf x).symm
  · rintro ⟨f,hf,_⟩ x y he
    apply (determines D x y).mp
    rw [← hf x, ← hf y]
    exact congrArg f (Subtype.ext he)

variable {D : Family X A} {E : Family Y B} {F : Family Z C}

/-- Closure requires the same answer law, even when names for continuations differ. -/
def Closed (D : Family X A) (E : Family Y B) (h : X → Y) :=
  ∀ b, ∃ a, ∃ e : (@Law (D.alphabet a) (D.fin a)) = (@Law (E.alphabet b) (E.fin b)),
    ∀ x, cast e (D.run a x) = E.run b (h x)

def Preserves (D : Family X A) (E : Family Y B) (h : X → Y) :=
  ∀ x y, same D x y → same E (h x) (h y)

theorem closure_preserves {h : X → Y} (hh : Closed D E h) : Preserves D E h := by
  intro x y he b
  obtain ⟨a, e, ha⟩ := hh b
  rw [← ha, ← ha, he a]

def lift (h : X → Y) (hh : Preserves D E h) : Record D → Record E :=
  Quotient.lift (Q E ∘ h) (fun x y e => (determines E _ _).mpr (hh x y e))

theorem recursive {h : X → Y} (hh : Closed D E h) :
    ∃! g : Record D → Record E, Q E ∘ h = g ∘ Q D := by
  refine ⟨lift h (closure_preserves hh), rfl, fun g hg => ?_⟩
  funext u
  induction u using Quotient.inductionOn with
  | _ x => exact (congrFun hg x).symm

theorem successive {h : X → Y} {g : Y → Z} (hh : Preserves D E h) (hg : Preserves E F g) :
    lift (g ∘ h) (D := D) (E := F) (fun x y e => hg _ _ (hh x y e)) =
      lift g hg ∘ lift h hh := by
  funext u
  induction u using Quotient.inductionOn
  rfl

theorem two_args (f : X → Y → Z)
    (hx : ∀ y, Preserves D F (fun x => f x y)) (hy : ∀ x, Preserves E F (f x))
    {x x' : X} {y y' : Y} (ex : same D x x') (ey : same E y y') :
    same F (f x y) (f x' y') :=
  fun a => (hx y x x' ex a).trans (hy x' y y' ey a)

theorem merged {h : X → Y} {x y : X} (ne : ¬same D x y) (e : same E (h x) (h y)) :
    ¬ ∃ g : Record E → Record D, Q D = g ∘ Q E ∘ h := by
  rintro ⟨g, hg⟩
  apply ne
  apply (determines D x y).mp
  rw [hg]
  exact congrArg g ((determines E _ _).mpr e)
end Obs
end Info
