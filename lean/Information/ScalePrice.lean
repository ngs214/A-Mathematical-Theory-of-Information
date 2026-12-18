import Information.ScaleDivision

noncomputable section
open Finset
open scoped Classical
namespace Info.Scale
variable {X Y : Type} [Fintype X] [Fintype Y] (B A : Chan)

theorem constant_sim (q : Law Y) : Sim B.W (fun _ : X => q) := by
  refine ⟨Y,_,q,(fun _ _ => Classical.choice B.nx),(fun y _ => y),fun x y => ?_⟩
  simp [Law.map,← ite_sum_zero,Law.total]

def centerValue (s : ℝ) (q : Law A.Y) := sInf (Set.range fun x => common s (A.W x) q)

theorem price_center (hB : ∀ i j, B.W i = B.W j) (s : ℝ) :
    IsGreatest (Set.range (centerValue A s)) (overlap s B.W A.W) := by
  obtain ⟨C,hc,he⟩ := (loss_game s B.W A.W).1
  have hb : B ≤ J 1 := by
    have hh : B.W = fun _ => B.W (Classical.choice B.nx) := funext (fun _ => hB _ _)
    change Sim _ B.W
    rw [hh]
    exact constant_sim _ _
  obtain ⟨q,hq⟩ := blind_constant (A:=A) C (sim_trans hb hc)
  rw [worst_eq,loss] at he
  constructor
  · refine ⟨q,?_⟩
    unfold centerValue
    simp only [common,hq] at he
    exact sub_right_injective he
  · rintro _ ⟨u,rfl⟩
    have hg := (loss_game s B.W A.W).2.1 (fun _ => u) (constant_sim B u)
    rw [loss,worst_eq] at hg
    unfold centerValue
    linarith

theorem center_zero (hB : ∀ i j, B.W i = B.W j) : overlap 0 B.W A.W = 0 := by
  obtain ⟨q,hq⟩ := (price_center B A hB 0).1
  rw [← hq]
  have he (x : A.X) : common 0 (A.W x) q = 0 := by
    simp [common,min_eq_right (Law.nonneg _ _)]
  simp [centerValue,he]

theorem simErr_lt (m : ℕ+) : simErr A m < 1 := by
  let q := Info.uniform A.Y
  have he := (loss_game 1 (J m).W A.W).2.1 (fun _ => q) (constant_sim _ _)
  obtain ⟨⟨x,E⟩,hx⟩ := at_peak (test 1 A.W (fun _ => q))
  have hh : test 1 A.W (fun _ => q) (x,E) ≤ 1-common 1 (A.W x) q :=
    (short_max _ _ _).2 (Set.mem_range_self E)
  obtain ⟨y,hy⟩ := positive (A.W x)
  have hp : 0 < common 1 (A.W x) q := by
    apply sum_pos' (fun i _ => le_min (Law.nonneg _ _) (mul_nonneg one_pos.le (Law.nonneg _ _)))
    exact ⟨y,mem_univ _,lt_min hy (by simp [q,Info.uniform,Fintype.card_pos])⟩
  exact (he.trans_eq hx).trans_lt (hh.trans_lt (sub_lt_self _ hp))

theorem list_singleton (M : ℕ+) :
    ∃ f : Fin M ≃ choices M 1, ∀ i d,
      (listChannel M 1 one_pos M.pos i).p d = if f i = d then 1 else 0 := by
  let f (i : Fin M) : choices M 1 := ⟨{i},by simp⟩
  have he (i : Fin M) (d : choices M 1) : f i = d ↔ i ∈ d.val := by
    obtain ⟨j,hj⟩ := card_eq_one.mp d.property
    simp [f,Subtype.ext_iff,hj]
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      simpa [f] using (he i (f j)).mp h
    · intro d
      obtain ⟨j,hj⟩ := card_eq_one.mp d.property
      exact ⟨j,Subtype.ext hj.symm⟩
  refine ⟨Equiv.ofBijective _ hf,?_⟩
  intro i d
  have hh : choiceCount 1 i = 1 := by
    simp only [choiceCount,← he]
    simp
  simp [listChannel,hh,he]

theorem list_average {R : Type} [Fintype R] (p : Law R) (m : ℕ+) (L : ℕ)
    (e : R → Fin m → A.X) (d : R → A.Y → Finset (Fin m)) (h : ∀ i y, (d i y).card ≤ L) :
    avg p (fun i => listHit A (e i) (d i)) ≤ lists A m L :=
  p.avg_le _ (fun i => (lists_best A m L).2 _ _ (h i))

end Info.Scale
