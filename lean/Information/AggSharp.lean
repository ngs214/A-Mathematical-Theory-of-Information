import Information.RankPenultimate
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Rank.Sharp

variable {N d : ℕ} {Ω I X Y Z : Type} [Fintype Ω] [Fintype I]
variable {p : Law Ω} {x : Ω → X} {A : Ω → Y} {B : Ω → Z}

structure Trial (d N : ℕ) where
  Ω : Type
  [finite : Fintype Ω]
  X : Type
  Y : Type
  Z : Type
  p : Law Ω
  x : Ω → X
  A : Ω → Y
  B : Ω → Z
  support : Fintype.card (Values x) ≤ d
  s : Orders p x A N
  t : Orders p x B N

attribute [instance] Trial.finite

def Trial.measure (u : Trial d N) (hn : 0 < N) (f : ℝ → ℝ) :=
  (u.p.pair (aux hn)).mean (fun z => f (err u.s u.t z))

def Trial.swap (u : Trial d N) : Trial d N where
  Ω := u.Ω
  X := u.X
  Y := u.Z
  Z := u.Y
  p := u.p
  x := u.x
  A := u.B
  B := u.A
  support := u.support
  s := u.t
  t := u.s

def half (v : ℝ) := (2:ℝ) ^ max v 0
def both (v : ℝ) := (2:ℝ) ^ |v| - 1
def H (d N : ℕ) := h (d*N) / h N

theorem Trial.flip (u : Trial d N) (hn : 0 < N) (f : ℝ → ℝ) :
    u.swap.measure hn f = u.measure hn (fun v => f (-v)) := by
  unfold Trial.measure
  change (u.p.pair _).mean (fun z => f (err u.t u.s z)) = _
  simp only [err_eq, neg_sub]

theorem Trial.half_bound (u : Trial d N) (hn : 0 < N) :
    u.measure hn half ≤ H d N := by
  refine le_trans ?_ (D_bound hn u.t (fun y => (row_size u.x u.B y).trans u.support))
  refine Law.mean_mono _ fun z => ?_
  rw [half,err_eq]
  exact rpow_le_rpow_of_exponent_le (by norm_num)
    (max_le (sub_le_self _ (D_nonneg u.s z)) (D_nonneg u.t z))

theorem Trial.both_bound (u : Trial d N) (hn : 0 < N) :
    u.measure hn both ≤ 2 * (H d N - 1) :=
  excess hn u.s u.t (fun y => (row_size u.x u.A y).trans u.support)
    (fun z => (row_size u.x u.B z).trans u.support)

theorem full_D (s : Orders p x A N) (hn : 0 < N)
    (he : ∀ y, Fintype.card (Row x A y) = d) :
    (p.pair (aux hn)).mean (fun z => (2:ℝ)^D s z) = H d N := by
  rw [D_moment]
  simp only [he,Law.mean_const,H]

theorem perfect_D (s : Orders p x x N) (z : Ω × Fin N) : D s z = 0 := by
  have hp : prob p x x z.1 = 1 := by
    rw [prob_eq]
    have e : atom p (fun v => (x v,x v)) z.1 = atom p x z.1 := by simp [atom]
    rw [e,div_self (atom_pos p x z.1).ne']
  let i := tag x x z.1
  have hu : R s z ≤ idx z.2 / prob p x x z.1 :=
    schedule _ (s i.1) (i.2,z.2)
  rw [hp,div_one] at hu
  have he := le_antisymm hu (schedule_lower _ (s i.1) (i.2,z.2))
  rw [D_eq,hp,he,logb_one,sub_zero,sub_self]

theorem card_onto (g : Ω → I) (hg : Function.Surjective g) :
    Fintype.card (Values g) = Fintype.card I := by
  apply Fintype.card_congr
  exact Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,fun i => ⟨⟨i,hg i⟩,rfl⟩⟩

theorem row_onto (x : Ω → I) (A : Ω → Y) (y : Values A)
    (he : ∀ i, ∃ z, x z = i ∧ A z = y.val) :
    Fintype.card (Row x A y) = Fintype.card I := by
  apply Fintype.card_congr
  apply Equiv.ofBijective Subtype.val
  refine ⟨Subtype.val_injective,fun i => ?_⟩
  obtain ⟨z,hz,e⟩ := he i
  exact ⟨⟨i,⟨z,e⟩,hz⟩,rfl⟩

def perfect (p : Law I) (N : ℕ) : Trial (Fintype.card I) N where
  Ω := I
  X := I
  Y := I
  Z := Unit
  p := p
  x := id
  A := id
  B := fun _ => ()
  support := (card_onto id Function.surjective_id).le
  s := orders p id id N
  t := orders p id (fun _ => ()) N

theorem half_attain (p : Law I) (hn : 0 < N) :
    (perfect p N).measure hn half = H (Fintype.card I) N := by
  simp only [perfect,Trial.measure,half,err_eq,perfect_D,sub_zero,
    max_eq_left (D_nonneg _ _)]
  exact full_D _ _ (fun y => row_onto _ _ _ (fun i => ⟨i,rfl,Subsingleton.elim _ _⟩))

theorem half_sharp (hd : 0 < d) (hn : 0 < N) :
    IsGreatest (Set.range (fun u : Trial d N => u.measure hn half)) (H d N) ∧
    IsGreatest (Set.range (fun u : Trial d N => u.measure hn (fun v => half (-v)))) (H d N) := by
  have e : ∃ u : Trial d N, u.measure hn half = H d N := by
    let p : Law (Fin d) := aux hd
    have k : ∃ u : Trial (Fintype.card (Fin d)) N, u.measure hn half = H (Fintype.card (Fin d)) N :=
      ⟨perfect p N,half_attain p hn⟩
    rw [Fintype.card_fin] at k
    exact k
  obtain ⟨u,hu⟩ := e
  refine ⟨⟨⟨u,hu⟩,?_⟩,⟨⟨u.swap,?_⟩,?_⟩⟩
  · rintro _ ⟨w,rfl⟩
    exact w.half_bound hn
  · dsimp only
    rw [Trial.flip]; simpa using hu
  · rintro _ ⟨w,rfl⟩
    dsimp only
    rw [← Trial.flip]
    exact w.swap.half_bound hn

end Info.Rank.Sharp
