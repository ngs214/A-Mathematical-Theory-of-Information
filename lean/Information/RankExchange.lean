import Information.RankDisclose

/-! The column data used to exchange a split across a common factor.
    Replacing column y by q supplies the missing square through column b. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X : Type} [Fintype X]

structure Exchange (A : Exp X) where
  y : A.Y
  b : A.Y
  q : X → ℝ
  i : X
  j : X
  ne : i ≠ j
  pi : 0 < column A y i
  pj : 0 < column A y j
  qpos : ∃ k, 0 < q k
  qnn : ∀ k, 0 ≤ q k
  square : ∀ k, column A b k * q k = column A y k * column A y k
  distinct : ¬ ∃ c : ℝ, 0 < c ∧ ∀ k, q k = c * column A y k

variable [Nonempty X] {A : Exp X}

lemma exchange_data (hr : reducedExp A) (hp : positiveColumn A.W) (hn : ¬isJ A) :
    Nonempty (Exchange A) := by
  obtain ⟨v,hv⟩ := hp
  have hh : ¬ ∀ z, v ≠ z → (branch A.W z).Subsingleton :=
    fun h => hn (spine_isJ (A:=A) (y:=v) ⟨hv,h⟩)
  push_neg at hh
  obtain ⟨y,hy,he⟩ := hh
  obtain ⟨i,hi,j,hj,hne⟩ := Set.not_subsingleton_iff.mp he
  by_cases h : ∀ k, 0 < column A y k
  · let q := fun k => column A y k * column A y k / column A v k
    have qpos (k : X) : 0 < q k := div_pos (mul_pos (h _) (h _)) (hv k)
    refine ⟨⟨y,v,q,i,j,hne,hi,hj,⟨i,qpos i⟩,fun k => (qpos k).le,fun k =>
      mul_div_cancel₀ _ (hv k).ne',?_⟩⟩
    rintro ⟨c,hc,hce⟩
    apply hy
    apply hr.2
    refine ⟨c⁻¹,inv_pos.mpr hc,fun k => ?_⟩
    have eq := (div_eq_iff (show column A v k ≠ 0 from (hv k).ne')).mp (hce k)
    rw [← div_eq_inv_mul,eq_div_iff hc.ne']
    apply mul_right_cancel₀ (h k).ne'
    change column A v k * c * column A y k = column A y k * column A y k
    rw [eq]
    ring
  · obtain ⟨k,hk⟩ := not_forall.mp h
    have hz : column A y k = 0 := le_antisymm (le_of_not_gt hk) ((A.W k).nonneg _)
    let q := fun t => column A y t + if t = k then 1 else 0
    refine ⟨⟨y,y,q,i,j,hne,hi,hj,⟨k,by simp [q,hz]⟩,
      fun t => add_nonneg ((A.W t).nonneg _) (by split <;> norm_num),?_,?_⟩⟩
    · intro t
      by_cases ht : t = k <;> simp [q,ht,hz]
    · rintro ⟨c,_,hc⟩
      simpa [q,hz] using hc k

namespace Exchange
variable (L : Exchange A)

def a := column A L.y
def t (z : A.Y) := if z = L.y then L.q else column A z
def pair (z : A.Y) : A.Y × A.Y := (if z = L.y then L.b else L.y,z)

omit [Fintype X] [Nonempty X] in
lemma pair_inj : Function.Injective L.pair :=
  fun _ _ h => congrArg Prod.snd h

omit [Fintype X] [Nonempty X] in
lemma pair_mul (z : A.Y) (k : X) :
    column A (L.pair z).1 k * L.t (L.pair z).2 k = column A z k * L.a k := by
  by_cases hz : z = L.y
  · subst z
    simpa [pair,t,a] using L.square k
  · simp [pair,t,a,hz,mul_comm]

omit [Fintype X] [Nonempty X] in
lemma t_nn (z : A.Y) (k : X) : 0 ≤ L.t z k := by
  unfold t
  split
  · exact L.qnn _
  · exact (A.W k).nonneg _

omit [Fintype X] [Nonempty X] in
lemma t_live (hr : reducedExp A) (z : A.Y) : ∃ k, 0 < L.t z k := by
  unfold t
  split
  · exact L.qpos
  · exact hr.1 z

omit [Fintype X] [Nonempty X] in
lemma t_distinct (hr : reducedExp A) (z : A.Y) :
    ¬∃ c : ℝ, 0 < c ∧ ∀ k, L.t z k = c * L.a k := by
  unfold t
  split
  · exact L.distinct
  · rename_i hn
    exact fun e => hn (hr.2 z L.y e)

omit [Fintype X] [Nonempty X] in
lemma total (k : X) : L.a k + ∑ z, L.t z k = 1 + L.q k := by
  rw [← add_sum_erase _ _ (mem_univ L.y)]
  have he : ∑ z ∈ univ.erase L.y, L.t z k = 1 - L.a k := by
    calc
      _ = ∑ z ∈ univ.erase L.y, (A.W k).p z :=
        sum_congr rfl fun z hz => by simp [t,(mem_erase.mp hz).1,column]
      _ = _ := by rw [sum_erase_eq_sub (mem_univ _),(A.W k).total]; rfl
  rw [he,show L.t L.y = L.q by simp [t]]
  ring

end Exchange
end Info.Rank
