import Information.ScaleCodes

/-! capacity.tex:267–284, 399–403. -/
noncomputable section
open Finset
open scoped Classical
namespace Info.Scale
instance law_nonempty {X : Type} [Fintype X] [Nonempty X] : Nonempty (Law X) :=
  ⟨Law.pure (Classical.arbitrary _)⟩

def out (A : Chan) (P : Law A.X) (y : A.Y) := ∑ x, P.p x * (A.W x).p y
def Psi (A : Chan) (P : Law A.X) (p : ℝ) :=
  ∑ y, (∑ x, P.p x * (A.W x).p y ^ p) ^ (1/p)
def mutualInfo (A : Chan) (P : Law A.X) :=
  ∑ x, ∑ y, P.p x * (A.W x).p y * bits ((A.W x).p y / out A P y)
def Ip (A : Chan) (P : Law A.X) (p : ℝ) :=
  if p = 1 then mutualInfo A P else p/(p-1) * bits (Psi A P p)
def induced (A : Chan) {M : ℕ+} (e : Fin M → A.X) := (uniform M).map e
def Chat (A : Chan) (M : ℕ+) (p : ℝ) := peak (fun e : Fin M → A.X => Ip A (induced A e) p)
def Cp (A : Chan) (p : ℝ) := sSup (Set.range (fun P => Ip A P p))
def Dp (A : Chan) (p : ℝ) := (2:ℝ)^(Cp A p)

theorem induced_eq (A : Chan) {M : ℕ+} (e : Fin M → A.X) (x : A.X) :
    (induced A e).p x = ((univ.filter fun i => e i = x).card:ℝ) / M.val := by
  simp only [induced,Law.map,uniform,← sum_filter,sum_const,nsmul_eq_mul,div_eq_mul_inv]

theorem induced_sum (A : Chan) {M : ℕ+} (e : Fin M → A.X) (g : A.X → ℝ) :
    (∑ x, (induced A e).p x * g x) = (∑ i, g (e i)) / M.val := by
  rw [induced,push_avg,div_eq_mul_inv,mul_comm]
  simp only [uniform,mul_sum]

end Info.Scale
