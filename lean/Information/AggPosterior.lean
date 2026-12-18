import Information.AggSupport
import Information.AggKL
noncomputable section
open Real Filter Topology Finset
open scoped Classical
namespace Info.Agg
open Rank

variable {Ω A Y Z : Type} [Fintype Ω] {N : ℕ}
variable {p : Rank.Law Ω} {X : Ω → A} {W : Ω → Y} {f : Y → Z}

def fineLaw (p : Rank.Law Ω) (X : Ω → A) (W : Ω → Y) (f : Y → Z) (y : Values W) :
    Info.Law (Row X (f ∘ W) (imageY W f y)) :=
  ⟨zeroExtend p X W f y,zeroExtend_nonneg p X W f y,zeroExtend_one p X W f y⟩

def roughLaw (p : Rank.Law Ω) (X : Ω → A) (W : Ω → Y) (f : Y → Z) (y : Values W) :
    Info.Law (Row X (f ∘ W) (imageY W f y)) :=
  let q := post p X (f ∘ W) (imageY W f y)
  ⟨q.mass,fun i => (q.pos i).le,q.total⟩

theorem gap_TV (p : Rank.Law Ω) (X : Ω → A) (W : Ω → Y) (f : Y → Z) (y : Values W) :
    min 1 (1:ℝ) - L p X W f y 1 = TV (fineLaw p X W f y) (roughLaw p X W f y) := by
  rw [← unit_gap,L_curve _ _ _ _ _ _ zero_le_one]
  congr 1
  rw [curve,jobs,List.map_map]
  exact (List.sum_toFinset _ (Finset.nodup_toList (Finset.univ))).symm.trans
      (by rw [Finset.toList_toFinset];rfl)

def powerLimit (p : Rank.Law Ω) (X : Ω → A) (W : Ω → Y) (f : Y → Z) (y : Values W)
    (r : ℝ) := zFinite (fineLaw p X W f y) (roughLaw p X W f y) r

theorem power_limit_eq (p : Rank.Law Ω) (X : Ω → A) (W : Ω → Y) (f : Y → Z)
    (y : Values W) {r : ℝ} (hr : 0 < r) :
    powerLimit p X W f y r =
    (post p X W y).mean (fun i => (2:ℝ)^((r-1)*truth p X W f y i)) := by
  rw [powerLimit,zFinite,← sum_subset (subset_univ (univ.image (inc X W f y))) ?_]
  · rw [sum_image (fun _ _ _ _ h => inc_inj X W f y h)]
    apply sum_congr rfl
    intro i _
    have ha := (post p X W y).pos i
    have hb := coarse_pos p X W f y i
    change zeroExtend p X W f y (inc X W f y i) ^ r * (coarse p X W f y i) ^ (1-r) =
      post p X W y i * (2:ℝ)^((r-1)*truth p X W f y i)
    rw [zeroExtend_at,truth,mul_comm (r-1),rpow_mul (by norm_num : (0:ℝ)≤2),
      rpow_logb (by norm_num) (by norm_num) (div_pos ha hb),div_rpow ha.le hb.le,
      rpow_sub ha,rpow_sub hb,rpow_sub hb,rpow_one,rpow_one]
    field_simp [(rpow_pos_of_pos ha r).ne',(rpow_pos_of_pos hb r).ne']
    ring
  · intro j _ hj
    have e : (fineLaw p X W f y).p j = 0 := by
      apply sum_eq_zero
      intro i hi
      exact if_neg (fun k => hj (mem_image.mpr ⟨i,hi,k⟩))
    rw [e,zero_rpow hr.ne',zero_mul]

theorem ratio_range (s : Orders p X (f ∘ W) N) (t : Orders p X W N) (y : Values W)
    (x : Row X W y × Fin N) :
    (post p X W y) x.1 ≤ (2:ℝ) ^ observed s t y x ∧
    (2:ℝ) ^ observed s t y x ≤ 1 / coarse p X W f y x.1 := by
  let i := (inc X W f y x.1,x.2)
  let u := s (imageY W f y)
  have hl := schedule_lower _ u i
  have hu := schedule _ u i
  have he := (post p X W y).pos x.1
  have hb := coarse_pos p X W f y x.1
  rw [observed,rpow_logb (by norm_num) (by norm_num) (div_pos (u.pos i) ((t y).pos x))]
  constructor
  · rw [le_div_iff₀ ((t y).pos x),mul_comm]
    exact ((le_div_iff₀ he).mp (schedule _ (t y) x)).trans hl
  · rw [div_le_iff₀ ((t y).pos x),one_div,inv_mul_eq_div]
    exact hu.trans (div_le_div_of_nonneg_right (schedule_lower _ (t y) x) hb.le)

theorem row_L1 (s : ∀ n, Orders p X (f ∘ W) (n+1)) (t : ∀ n, Orders p X W (n+1))
    (y : Values W) :
    Tendsto (fun n => ((post p X W y).pair (aux (Nat.succ_pos n))).mean
      (fun x => |observed (s n) (t n) y x - truth p X W f y x.1|)) atTop (𝓝 0) := by
  have hl := paired_Lr s t (le_refl (1:ℝ))
  simp only [rpow_one] at hl
  have h := hl.div_const (obs p X W y)
  rw [zero_div] at h
  apply squeeze_zero (fun n => Rank.Law.mean_nonneg _ fun _ => abs_nonneg _) _ h
  intro n
  rw [le_div_iff₀' ((obs p X W).pos y)]
  let g := fun (z : Values W) (x : Row X W z × Fin (n+1)) =>
    |observed (s n) (t n) z x - truth p X W f z x.1|
  have he := conditional p X W (Nat.succ_pos n) g
  refine le_trans ?_ he.le
  exact single_le_sum (f := fun z => obs p X W z *
    ((post p X W z).pair (aux (Nat.succ_pos n))).mean (g z))
    (fun z _ => mul_nonneg ((obs p X W).pos _).le
      (Rank.Law.mean_nonneg _ fun _ => abs_nonneg _)) (mem_univ y)

end Info.Agg
