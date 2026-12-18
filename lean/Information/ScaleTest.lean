import Information.ScaleRankRates
import Information.Rank
import Information.ScaleSibson

/-! Tests of a code, app_spectrum.tex:1–62. -/
noncomputable section
open Finset
open scoped Classical
namespace Info.Scale

abbrev Stat := (A : Chan) → Law A.X → A.X → A.Y → ℝ

def likelihood : Stat := fun A P x y => (A.W x).p y / out A P y

/-- Any deterministic choices within the ties are allowed. -/
structure Tie where
  prior : ∀ (A : Chan) (P : Law A.X), Rank.Sorted P.p
  posterior : ∀ (A : Chan) (P : Law A.X) (y : A.Y),
    Rank.Sorted (fun x => P.p x * (A.W x).p y)

def standardTie : Tie := ⟨fun _ _ => Rank.sort _,fun _ _ _ => Rank.sort _⟩
def rankRatio (τ : Tie) : Stat :=
  fun A P x y => (τ.prior A P).rank x / (τ.posterior A P y).rank x

def chance (A : Chan) (P : Law A.X) (E : A.X → A.Y → Prop) :=
  ∑ x, ∑ y, if E x y then P.p x * (A.W x).p y else 0

def testProb (T : Stat) (A : Chan) (P : Law A.X) (t : ℝ) :=
  chance A P (fun x y => t ≤ T A P x y)
def bestTest (T : Stat) (A : Chan) (t : ℝ) :=
  sSup (Set.range (fun P => testProb T A P t))

variable {A : Chan} {t : ℝ} {X : Type} [Fintype X]
theorem out_nn (A : Chan) (P : Law A.X) (y : A.Y) : 0 ≤ out A P y :=
  sum_nonneg fun x _ => mul_nonneg (P.nonneg _) (Law.nonneg _ _)
theorem out_total (A : Chan) (P : Law A.X) : (∑ y, out A P y) = 1 := by
  unfold out
  rw [sum_comm]
  simp [← mul_sum,Law.total]

theorem chance_unit (A : Chan) (P : Law A.X) (E : A.X → A.Y → Prop) :
    chance A P E ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · apply sum_nonneg
    intro x _
    apply sum_nonneg
    intro y _
    split
    · exact mul_nonneg (P.nonneg _) (Law.nonneg _ _)
    · exact le_rfl
  · unfold chance
    rw [sum_comm,← out_total A P]
    apply sum_le_sum
    intro y _
    apply sum_le_sum
    intro x _
    split
    · exact le_rfl
    · exact mul_nonneg (P.nonneg _) (Law.nonneg _ _)


theorem best_unit (T : Stat) (A : Chan) (t : ℝ) : bestTest T A t ∈ Set.Icc (0:ℝ) 1 := by
  have hh (P : Law A.X) : testProb T A P t ∈ Set.Icc (0:ℝ) 1 := chance_unit _ _ _
  have hb : ∀ x ∈ Set.range (fun P => testProb T A P t), x ≤ 1 := by
    rintro _ ⟨P,rfl⟩
    exact (hh P).2
  exact ⟨(hh (Classical.arbitrary _)).1.trans (le_csSup ⟨1,hb⟩ (Set.mem_range_self _)),
    csSup_le (Set.range_nonempty _) hb⟩

theorem test_le_best (T : Stat) (A : Chan) (P : Law A.X) (t : ℝ) :
    testProb T A P t ≤ bestTest T A t := by
  apply le_csSup _ (Set.mem_range_self P)
  refine ⟨1,?_⟩
  rintro _ ⟨q,rfl⟩
  exact (chance_unit _ _ _).2

theorem sup_lower (T : Stat) (A : Chan) (t w z : ℝ) (hw : 0 ≤ w)
    (h : ∀ P, testProb T A P t * w ≤ z) : bestTest T A t * w ≤ z := by
  rcases hw.eq_or_lt with he|he
  · simpa [← he] using h (Classical.arbitrary _)
  rw [← le_div_iff₀ he]
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨P,rfl⟩
  exact (le_div_iff₀ he).mpr (h P)

theorem blind_upper (A : Chan) (D : Task A.X A.Y) {v : ℝ}
    (h : ∀ y, (∑ x, D.matrix x y) ≤ v) : blind A D ≤ v := by
  obtain ⟨e,d,he⟩ := achieve (J 1) D.matrix
  refine he.le.trans ?_
  have hh (x : A.X) : e x = (0:Fin 1) := Fin.eq_zero _
  simp only [gain,hh]
  refine le_trans ?_ (h (d (0:Fin 1)))
  apply sum_le_sum
  intro x _
  simp [J,avg,idChan,Law.pure,ite_mul]

def yesTask (A : Chan) (P : Law A.X) (E : A.X → A.Y → Prop) : Task A.X A.Y :=
  ⟨P,fun x y => if E x y then 1 else 0,fun _ _ => by dsimp only; split <;> simp⟩

theorem chance_pm (A : Chan) (P : Law A.X) (E : A.X → A.Y → Prop)
    (ht : 1 < t) (m : ℕ+) (h : ∀ y, (∑ x, if E x y then P.p x else 0) ≤ 1/t) :
    chance A P E * (1 - 1/t)^(m.val-1) ≤ pm A m := by
  let D := yesTask A P E
  have h0 : 0 ≤ blind A D := (sum_nonneg fun x _ => D.nonneg x (Classical.choice A.ny)).trans
    (blind_col A D _)
  have h1 : blind A D ≤ 1/t := by
    apply blind_upper
    intro y
    simpa [D,yesTask,Task.matrix,mul_ite] using h y
  have hu : 1/t ≤ 1 := (div_le_one (zero_lt_one.trans ht)).mpr ht.le
  apply le_trans _ (greedy_power A D m h0 (h1.trans hu))
  have he : dot D.matrix A.W = chance A P E := by
    simp [dot,D,yesTask,Task.matrix,chance,mul_ite,ite_mul]
  rw [he]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hu)
    (sub_le_sub_left h1 _) _) (chance_unit _ _ _).1

theorem likelihood_column (P : Law A.X) (ht : 1 < t) (y : A.Y) :
    (∑ x, if t ≤ likelihood A P x y then P.p x else 0) ≤ 1/t := by
  have ht' := zero_lt_one.trans ht
  rcases (out_nn A P y).eq_or_lt with h|h
  · simp [likelihood,← h,not_le_of_gt ht',ht'.le]
  apply (le_div_iff₀ ht').mpr
  apply le_of_mul_le_mul_right _ h
  rw [one_mul,sum_mul,sum_mul]
  apply sum_le_sum
  intro x _
  split
  · next he =>
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ h).mp he) (P.nonneg _)
  · simpa using mul_nonneg (P.nonneg x) ((A.W x).nonneg y)

theorem likelihood_lower (A : Chan) (ht : 1 < t) (m : ℕ+) :
    bestTest likelihood A t * (1 - 1/t)^(m.val-1) ≤ pm A m := by
  apply sup_lower
  · exact pow_nonneg (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans ht)).mpr ht.le)) _
  · intro P
    exact chance_pm A P _ ht m (likelihood_column P ht)

def flat (s : Finset X) (hs : s.Nonempty) : Law X where
  p x := if x ∈ s then (s.card:ℝ)⁻¹ else 0
  nonneg x := by split <;> positivity
  total := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr (card_pos.mpr hs)).ne'

theorem likelihood_upper (A : Chan) (ht : 1 < t) (m : ℕ+) :
    pm A m ≤ bestTest likelihood A t + t / m.val := by
  obtain ⟨e,d,he⟩ := (pm_best A m).1
  let P := (uniform m).map e
  have hx (y : A.Y) : (m.val:ℝ)⁻¹ ≤ P.p (e (d y)) := by
    refine le_trans ?_ (single_le_sum (s:=univ) (f:=fun i =>
      if e i = e (d y) then (uniform m).p i else 0) ?_ (mem_univ (d y)))
    · simp [uniform]
    · intro i _
      dsimp only
      split
      · exact Law.nonneg _ _
      · exact le_rfl
  apply le_trans _ (add_le_add (test_le_best likelihood A P t) le_rfl)
  rw [he,hit,testProb,chance,sum_comm]
  conv_rhs => rhs; lhs; rw [← mul_one t,← out_total A P,mul_sum]
  rw [sum_div,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have hp : (0:ℝ) < m.val := Nat.cast_pos.mpr m.pos
  let x := e (d y)
  have hnn : ∀ z ∈ univ, 0 ≤ if t ≤ likelihood A P z y then P.p z * (A.W z).p y else 0 := by
    intro z _
    split
    · exact mul_nonneg (P.nonneg _) (Law.nonneg _ _)
    · exact le_rfl
  by_cases h : t ≤ likelihood A P x y
  · apply le_add_of_le_of_nonneg _ (div_nonneg
      (mul_nonneg (zero_lt_one.trans ht).le (out_nn _ _ _)) hp.le)
    apply le_trans _ (single_le_sum hnn (mem_univ x))
    rw [if_pos h,div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right (hx y) (Law.nonneg _ _)
  · apply le_add_of_nonneg_of_le (sum_nonneg hnn)
    apply div_le_div_of_nonneg_right _ hp.le
    rcases (out_nn A P y).eq_or_lt with hz|hz
    · have hg := single_le_sum (s:=univ) (f:=fun z => P.p z * (A.W z).p y)
        (fun z _ => mul_nonneg (P.nonneg _) (Law.nonneg _ _)) (mem_univ x)
      rw [← hz,mul_zero]
      exact nonpos_of_mul_nonpos_right (hg.trans_eq hz.symm) ((inv_pos.mpr hp).trans_le (hx y))
    · exact ((div_lt_iff₀ hz).mp (lt_of_not_ge h)).le

end Info.Scale
