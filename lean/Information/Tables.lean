import Information.Game
noncomputable section
open Finset
open scoped Classical
namespace Info.Tables

variable {X Z U V B : Type} [Fintype X] [Fintype Z] [Fintype U] [Fintype V] [Fintype B]
variable {Y : Z → Type} [∀ z, Fintype (Y z)]

/-- State-preserving postprocessing. No state-dependent choice of the kernel. -/
def post (K : Channel X U) (D : Channel U V) : Channel X V := fun x =>
  ⟨fun v => ∑ u, (K x).p u * (D u).p v, fun _ => sum_nonneg fun u _ =>
    mul_nonneg ((K x).nonneg u) ((D u).nonneg _), by
    rw [sum_comm]
    simp [← mul_sum,Law.total]⟩

def On (S : Set X) (K : Channel X U) (W : Channel X V) (D : Channel U V) :=
  ∀ x ∈ S, ∀ v, (W x).p v = ∑ u, (K x).p u * (D u).p v

def Supplies (S : Set X) (K : Channel X U) (W : Channel X V) : Prop :=
  ∃ D, On S K W D

def Equivalent (S : Set X) (K : Channel X U) (W : Channel X V) : Prop :=
  Supplies S K W ∧ Supplies S W K

omit [Fintype X] in
theorem Supplies.refl (S : Set X) (K : Channel X U) : Supplies S K K := by
  exact ⟨idChan U,fun x _ u => by simp [idChan,Law.pure,mul_ite]⟩

omit [Fintype X] in
theorem Supplies.trans {S : Set X} {K : Channel X U} {W : Channel X V} {T : Channel X B}
    (h : Supplies S K W) (k : Supplies S W T) : Supplies S K T := by
  obtain ⟨D,hD⟩ := h
  obtain ⟨E,hE⟩ := k
  refine ⟨post D E,fun x hx b => ?_⟩
  simp only [hE x hx,hD x hx,post,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

omit [Fintype X] in
theorem Supplies.mono {S T : Set X} {K : Channel X U} {W : Channel X V}
    (h : Supplies S K W) (he : T ⊆ S) : Supplies T K W := by
  obtain ⟨D,hD⟩ := h
  exact ⟨D,fun x hx => hD x (he hx)⟩

abbrev Table (Y : Z → Type) := ∀ z, Y z
abbrev Family (X : Type) (Y : Z → Type) [∀ z, Fintype (Y z)] := ∀ z : Z, Channel X (Y z)

def independently (q : ∀ z, Law (Y z)) : Law (Table Y) where
  p t := ∏ z, (q z).p (t z)
  nonneg t := prod_nonneg fun z _ => (q z).nonneg _
  total := by
    rw [← Fintype.prod_sum (κ := Y) (fun z y => (q z).p y)]
    simp [Law.total]

theorem marginal (q : ∀ z, Law (Y z)) (z : Z) (y : Y z) :
    ((independently q).map (fun t => t z)).p y = (q z).p y := by
  let g := fun i (u : Y i) => if h : i = z then
      if (h ▸ u : Y z) = y then (1:ℝ) else 0 else 1
  let w := fun i (u : Y i) => (q i).p u * g i u
  have h : (∏ i, ∑ u, w i u) = (q z).p y := by
    rw [prod_eq_single z]
    · simp [w,g,mul_ite]
    · intro i _ hi
      simp [w,g,hi,Law.total]
    · simp
  rw [← h,Fintype.prod_sum (κ := Y)]
  apply sum_congr rfl
  intro t _
  dsimp only [Law.map,independently,w]
  rw [prod_mul_distrib,prod_eq_single z (f := fun i => g i (t i))]
  · simp [g]
  · intro i _ hi
    simp [g,hi]
  · simp

def read (Y : Z → Type) [∀ z, Fintype (Y z)] (z : Z) : Channel (Table Y) (Y z) :=
  fun t => Law.pure (t z)

def support (p : Law (X × Z)) (z : Z) := {x : X | 0 < p.p (x,z)}

/-- D4. K depends on X alone. The same K is used before the quantifier over z. -/
def Common (S : Z → Set X) (W : Family X Y) (K : Channel X U) :=
  ∀ z : Z, Supplies (S z) K (W z)

/-- D5. -/
def Compatible (S : Z → Set X) (W : Family X Y) (K : Channel X U) :=
  ∀ z : Z, Equivalent (S z) K (W z)

def Admits (S : Z → Set X) (W : Family X Y) :=
  ∃ (U : Type) (_ : Fintype U) (K : Channel X U), Compatible S W K

def Feasible (S : Z → Set X) (W : Family X Y) (Q : Channel X (Table Y)) :=
  ∀ z : Z, On (S z) Q (W z) (read Y z)

def Least (S : Z → Set X) (W : Family X Y) (K : Channel X U) :=
  Common S W K ∧ ∀ (V : Type) (_ : Fintype V) (K' : Channel X V), Common S W K' →
    ∀ z : Z, Supplies (S z) K' K

variable {S : Z → Set X} {W : Family X Y} {K : Channel X U} {Q : Channel X (Table Y)}

theorem table_marginal (m : Law (Table Y)) (z : Z) (y : Y z) :
    (∑ t, m.p t * (read Y z t).p y) = (m.map (fun t => t z)).p y := by
  simp [read,Law.pure,Law.map,mul_ite]

omit [Fintype X] in
theorem feasible_nonempty (S : Z → Set X) (W : Family X Y) :
    ∃ Q : Channel X (Table Y), Feasible S W Q := by
  refine ⟨fun x => independently (fun z => W z x),fun z x _ y => ?_⟩
  rw [table_marginal,marginal]

omit [Fintype X] in
theorem Feasible.common (h : Feasible S W Q) : Common S W Q :=
  fun z => ⟨_,h z⟩

/- L4. A decoder from U alone generates a single feasible table. -/
omit [Fintype X] in
theorem reduction : Common S W K ↔
    ∃ Q : Channel X (Table Y), Feasible S W Q ∧ Supplies Set.univ K Q := by
  constructor
  · intro h
    choose D hd using h
    let E := fun u => independently (fun z => D z u)
    refine ⟨post K E,?_,E,fun _ _ _ => rfl⟩
    intro z x hx y
    rw [hd z x hx y]
    simp only [post,sum_mul,mul_assoc]
    rw [sum_comm (s := univ) (t := univ) (f := fun t u =>
      (K x).p u * ((E u).p t * (read Y z t).p y))]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_sum,table_marginal]
    exact congrArg ((K x).p u * ·) (marginal (fun z => D z u) z y).symm
  · rintro ⟨T,hT,hK⟩ z
    exact (hK.mono (Set.subset_univ _)).trans (hT.common z)

omit [Fintype X] [Fintype Z] in
theorem Compatible.common (h : Compatible S W K) : Common S W K :=
  fun z => (h z).1

omit [Fintype X] [Fintype Z] in
theorem Compatible.least (h : Compatible S W K) : Least S W K :=
  ⟨h.common,fun _ _ _ hc z => (hc z).trans (h z).2⟩

omit [Fintype X] in
theorem compatible_table : Admits S W ↔
    ∃ Q : Channel X (Table Y), Feasible S W Q ∧ Compatible S W Q := by
  constructor
  · rintro ⟨U,inst,K,h⟩
    obtain ⟨T,ht,hk⟩ := reduction.mp h.common
    exact ⟨T,ht,fun z => ⟨ht.common z,(h z).2.trans (hk.mono (Set.subset_univ _))⟩⟩
  · rintro ⟨T,_,hT⟩
    exact ⟨_,inferInstance,T,hT⟩

omit [Fintype X] [Fintype Z] in
theorem overlap (h : Admits S W) (u v : Z) :
    Equivalent (S u ∩ S v) (W u) (W v) := by
  obtain ⟨U,inst,K,hK⟩ := h
  exact ⟨((hK u).2.mono Set.inter_subset_left).trans ((hK v).1.mono Set.inter_subset_right),
    ((hK v).2.mono Set.inter_subset_right).trans ((hK u).1.mono Set.inter_subset_left)⟩

end Info.Tables
