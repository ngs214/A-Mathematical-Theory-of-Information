import Information.AggBoundary
noncomputable section
open Finset Real
open scoped Classical
namespace Info.Obs
open Bayes Tables

variable {X : Type} [Fintype X]

abbrev Col (X : Type) := X → ℝ

def atom (x : X) : Col X := fun i => if x = i then 1 else 0

/-- Homogeneous column tests which ignore private disclosures. -/
structure Test (X : Type) where
  f : Col X → ℝ
  scale : ∀ (s : ℝ), 0 ≤ s → ∀ a, f (s • a) = s * f a
  disclose : ∀ x, f (atom x) = 0

def sig (P : Exp X) (f : Test X) := ∑ y, f.f (fun x => (P.W x).p y)

omit [Fintype X] in
theorem Test.zero (f : Test X) : f.f 0 = 0 := by
  simpa using f.scale 0 le_rfl 0

omit [Fintype X] in
theorem Test.private_col (f : Test X) (s : ℝ) (hs : 0 ≤ s) (x : X) :
    f.f (s • atom x) = 0 := by rw [f.scale s hs,f.disclose,mul_zero]

omit [Fintype X] in
def cutTest (f : Test X) (a : Col X) (ha : ∀ i, 0 ≤ a i) : Test X where
  f b := f.f (a * b)
  scale s hs b := by
    rw [← f.scale s hs]
    congr 1
    funext i
    simp [mul_left_comm]
  disclose x := by
    have h : a * atom x = a x • atom x := by
      funext i
      by_cases hi : x = i
      · simp [atom,hi]
      · simp [atom,hi]
    rw [h]
    exact f.private_col _ (ha x) _

def priorLaw (X : Type) [Fintype X] [Nonempty X] : Rank.Law X where
  mass _ := 1 / (Fintype.card X : ℝ)
  pos _ := by positivity
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

def mg (p : Rank.Law X) (a : Col X) := ∑ i, p i * a i

def direction (p : Rank.Law X) (a : Col X) : Col X :=
  fun i => p i * a i / mg p a

def centered (g : Col X → ℝ) (u : Col X) := g u - ∑ i, u i * g (atom i)

def moment (p : Rank.Law X) (g : Col X → ℝ) : Test X where
  f a := mg p a * centered g (direction p a)
  scale s hs a := by
    rcases hs.eq_or_lt with e|h
    · subst s
      simp [mg]
    have hm : mg p (s • a) = s * mg p a := by
      rw [mg,mg,mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm (p i) s (a i)
    have hd : direction p (s • a) = direction p a := by
      funext i
      simp only [direction,hm,Pi.smul_apply,smul_eq_mul,mul_left_comm (p i) s,
        mul_div_mul_left _ _ h.ne']
    rw [hd,hm,mul_assoc]
  disclose x := by
    have hm : mg p (atom x) = p x := by simp [mg,atom,mul_ite]
    have he : direction p (atom x) = atom x := by
      funext i
      rw [direction,hm]
      by_cases e : x = i
      · subst i; simp [atom,div_self (p.pos _).ne']
      · simp [atom,e]
    rw [he,centered]
    have k : ∑ i, atom x i * g (atom i) = g (atom x) := by simp [atom,ite_mul]
    rw [k,sub_self,mul_zero]

theorem sig_moment (p : Rank.Law X) (P : Exp X) (g : Col X → ℝ) :
    sig P (moment p g) = Rank.value p P.W g - ∑ i, p i * g (atom i) := by
  change (∑ y, mass p.mass P.W y * (g (posterior p.mass P.W y) -
    ∑ i, posterior p.mass P.W y i * g (atom i))) = _
  simp only [mul_sub,sum_sub_distrib,Rank.value]
  congr 1
  simp only [mul_sum,← mul_assoc,mass_post (Rank.source_nn p)]
  rw [sum_comm]
  simp only [← sum_mul,← mul_sum,Law.total,mul_one]

theorem sig_iff [Nonempty X] (P Q : Exp X) :
    (∀ f, sig P f = sig Q f) ↔ Equivalent Set.univ P.W Q.W := by
  let p := priorLaw X
  constructor
  · intro h
    apply (Rank.experiment_recovery p P.W Q.W).mpr
    funext u
    rw [Rank.value_indicator,Rank.value_indicator]
    have k := h (moment p (fun w => if w = u then 1 else 0))
    rw [sig_moment,sig_moment] at k
    exact sub_left_injective k
  · intro h f
    have e : ∀ R : Exp X, sig R f =
        Rank.value p R.W (fun v => f.f (Rank.biasRoot p v)) := by
      intro R
      refine sum_congr rfl fun y _ => ?_
      have hh : (fun i => (R.W i).p y) =
          mass p.mass R.W y • Rank.biasRoot p (posterior p.mass R.W y) :=
        funext fun i => Rank.post_scale p R.W y i
      rw [hh,f.scale _ (mass_nn (Rank.source_nn p) _ _)]
    exact (e P).trans ((Rank.value_invariant p P.W Q.W h _).trans (e Q).symm)

end Info.Obs
