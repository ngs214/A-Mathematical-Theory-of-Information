import Information.RankSplit

/-! Implement the pair of experiments in the split construction. The two
    labels of an unsplit column are identical halves. -/
noncomputable section
namespace Info.Rank.Exchange
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X U : Type} [Fintype X] [Nonempty X] [Fintype U] [Nonempty U]
variable {A : Exp X} (L : Exchange A)

def gamma := (peak (fun k => 1 + L.q k))⁻¹

lemma gamma_pos : 0 < L.gamma :=
  inv_pos.mpr ((add_pos_of_pos_of_nonneg one_pos (L.qnn L.i)).trans_le
    (le_peak (fun k => 1 + L.q k) L.i))

def rest (k : X) := 1 - L.gamma * (1 + L.q k)

lemma rest_nn (k : X) : 0 ≤ L.rest k := by
  rw [rest,sub_nonneg,gamma,← div_eq_inv_mul]
  have hp := inv_pos.mp L.gamma_pos
  exact (div_le_one hp).mpr (le_peak (fun k => 1 + L.q k) k)

def initial : Option A.Y → X → ℝ
  | none => L.a
  | some z => L.t z

omit [Fintype X] [Nonempty X] in
lemma initial_nn (z : Option A.Y) (k : X) : 0 ≤ L.initial z k := by
  cases z
  · exact (A.W k).nonneg _
  · exact L.t_nn _ _

def amount (left : Bool) (ε : ℝ) (z : Option A.Y) :=
  if left = z.isSome then ε else 0

def exchangeExp (left : Bool) (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1) : Exp X :=
  ⟨Option (Option A.Y × Bool),fun k =>
    ⟨fun z => match z with
       | none => L.rest k
       | some (v,s) => L.gamma * piece L.i (amount (A:=A) left ε v) (L.initial v) s k,
     fun z => by
       rcases z with _|⟨v,s⟩
       · exact L.rest_nn _
       · exact mul_nonneg L.gamma_pos.le (piece_nn L.i
          (by unfold amount; split; exact he; exact le_rfl)
          (by unfold amount; split; exact he'; exact zero_le_one) _ (L.initial_nn v) s k),
     by
       rw [Fintype.sum_option,Fintype.sum_prod_type]
       simp only [Fintype.sum_bool,← mul_add,pieces,← mul_sum]
       rw [Fintype.sum_option]
       simp only [initial,L.total,rest]
       ring⟩⟩

lemma exchange_payoff (left : Bool) (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1) (F : X → U → ℝ) :
    payoff (L.exchangeExp left ε he he') F =
      scoreCol F L.rest + L.gamma * ∑ z, (bonus L.i (amount (A:=A) left ε z) F (L.initial z) +
        scoreCol F (L.initial z)) := by
  have hh (z : Option A.Y) (s : Bool) :
      column (L.exchangeExp left ε he he') (some (z,s)) =
      fun k => L.gamma * piece L.i (amount (A:=A) left ε z) (L.initial z) s k := rfl
  have hr : column (L.exchangeExp left ε he he') none = L.rest := rfl
  rw [payoff]
  change (∑ z : Option (Option A.Y × Bool), scoreCol F (column (L.exchangeExp left ε he he') z)) = _
  rw [Fintype.sum_option,Fintype.sum_prod_type,hr]
  simp only [hh,score_mul F _ L.gamma_pos.le,← mul_sum,bonus,sub_add_cancel]

lemma exchange_diff (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1) (F : X → U → ℝ) :
    payoff (L.exchangeExp true ε he he') F - payoff (L.exchangeExp false ε he he') F =
      L.gamma * ((∑ z, bonus L.i ε F (L.t z)) - bonus L.i ε F L.a) := by
  rw [exchange_payoff,exchange_payoff]
  simp [Fintype.sum_option,amount,initial,bonus_zero,sum_add_distrib]
  ring

omit [Nonempty X] in
lemma product_bonus (ε : ℝ) (F : X → U → ℝ) :
    ∑ y, bonus L.i ε (reweight F (column A y)) L.a ≤
    ∑ y, ∑ z, bonus L.i ε (reweight F (column A y)) (L.t z) := by
  let g (w : A.Y × A.Y) := bonus L.i ε (reweight F (column A w.1)) (L.t w.2)
  have h : ∑ y, g (L.pair y) ≤ ∑ w, g w := by
    rw [← sum_image (f:=g) L.pair_inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => bonus_nn _ _ _ _)
  rw [Fintype.sum_prod_type] at h
  apply le_trans _ h
  refine sum_le_sum fun y _ => ?_
  unfold g
  rw [bonus_mul,bonus_mul,show (fun k => column A (L.pair y).1 k * L.t (L.pair y).2 k) =
    (fun k => column A y k * L.a k) from funext (L.pair_mul y)]

lemma product_compare (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    dom (joinE A (L.exchangeExp true ε he he')) (joinE A (L.exchangeExp false ε he he')) := by
  apply dom_of_payoff
  intro V _ _ F
  rw [← sub_nonneg,product_payoff,product_payoff,← sum_sub_distrib]
  simp only [exchange_diff,← mul_sum,sum_sub_distrib]
  exact mul_nonneg L.gamma_pos.le (sub_nonneg.mpr (L.product_bonus ε F))

lemma isolated_gap (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 1) (u : X → ℝ)
    (hu : proj u L.a = 0)
    (ht : ∀ z, |ε * (u L.i * L.t z L.i)| ≤ |proj u (L.t z)|) :
    payoff (L.exchangeExp false ε he he') (absTest u) -
      payoff (L.exchangeExp true ε he he') (absTest u) =
      L.gamma * (ε * L.a L.i * |u L.i|) := by
  rw [← neg_sub,exchange_diff]
  have hz (z : A.Y) : bonus L.i ε (absTest u) (L.t z) = 0 :=
    abs_bonus_zero _ _ _ _ (ht z)
  simp [hz,abs_bonus,hu,abs_mul,abs_of_nonneg he,abs_of_pos (show 0 < L.a L.i from L.pi)]
  left
  ring

end Info.Rank.Exchange
