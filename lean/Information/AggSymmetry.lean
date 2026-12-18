import Information.AggDilution
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Obs
open Bayes

variable {X Y : Type} [Fintype X] [Fintype Y] {F : Exp X → ℝ}

def switch (P : Exp X) (e : Equiv.Perm X) : Exp X := ⟨P.Y,P.W ∘ e⟩

def Transitive (F : Exp X → ℝ) :=
  ∀ i j : X, ∃ e : Equiv.Perm X, e i = j ∧ ∀ P, F (switch P e) = F P

theorem transitive_score {p : Param X} (h : represents F p) (hs : Transitive F) :
    (∀ i, p.t.p i = 1 / Fintype.card X) ∧ p.states = Set.univ ∧
    (∀ P, F P = ∑ y, (∏ i, (P.W i).p y) ^ (1 / (Fintype.card X:ℝ))) := by
  haveI : Nonempty X := p.two.nonempty.to_subtype.map Subtype.val
  have hm : ∀ i j : X, p.t.p i = p.t.p j := by
    intro i j
    obtain ⟨e,rfl,he⟩ := hs i j
    have eq : switch (probe (e i) (1/2) (by norm_num) (by norm_num)) e =
        probe i (1/2) (by norm_num) (by norm_num) := by
      unfold switch probe
      congr 1
      funext x
      simp [e.injective.eq_iff]
    rw [probe_recover h,probe_recover h (e i),← eq,he]
  have hw : ∀ i, p.t.p i = 1 / Fintype.card X := by
    intro i
    have he := p.t.total
    simp_rw [fun j => hm j i] at he
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at he
    exact (eq_div_iff (by positivity)).mpr he
  have ha : pos p.t = Set.univ := by
    ext i
    simp [pos,hw]
    positivity
  have hk : p.states = Set.univ :=
    Set.eq_univ_of_subset (ha ▸ p.contains : Set.univ ⊆ p.states) rfl
  refine ⟨hw,hk,fun P => ?_⟩
  rw [show F = _ from h,formula,hk,← ha,on_support]
  apply sum_congr rfl
  intro y _
  simp_rw [hw]
  exact Real.finset_prod_rpow _ _ (fun i _ => (P.W i).nonneg y) _

theorem positive_limit {I : Type} {l : Filter I} (t : Law X) (K : Channel X Y)
    (u : I → Law X) (hu : ∀ᶠ j in l, ∀ i, 0 < (u j).p i)
    (ht : ∀ i, Tendsto (fun j => (u j).p i) l (𝓝 (t.p i))) :
    Tendsto (fun j => Rank.hell K (u j).p) l (𝓝 (transform t Set.univ K)) := by
  apply tendsto_finset_sum
  intro y _
  unfold gated
  split
  · next h =>
    apply tendsto_finset_prod
    intro i _
    exact tendsto_const_nhds.rpow (ht i) (Or.inl (h i (Set.mem_univ i)).ne')
  · next h =>
    push_neg at h
    obtain ⟨i,_,hi⟩ := h
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hu] with j hj
    symm
    apply prod_eq_zero (mem_univ i)
    rw [le_antisymm hi ((K i).nonneg y),zero_rpow (hj i).ne']

end Info.Obs
