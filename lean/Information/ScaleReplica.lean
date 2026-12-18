import Information.AggRound
import Information.AggSign
import Information.AggHarmonic

noncomputable section
open Real
namespace Info.Agg
variable {F : Score}

theorem single_duplicate (h : AxB F) (hn : F [unit] = 0) (ha : AxA F)
    (L R : Block) (x : W) :
    F (L ++ [x,x] ++ R) - F (L ++ [x] ++ R) ∈ Set.Icc (min 0 (b F)) (max 0 (b F)) := by
  have he : F [x,x] - F [x] = b F := (duplicate_two h hn ha [x] (by simp)).2
  have hh : F (L ++ [x,x]) - F (L ++ [x]) ∈ Set.Icc (min 0 (b F)) (max 0 (b F)) := by
    by_cases hl : L = []
    · simp [hl,he]
    simpa only [he,sub_self,Set.mem_Icc] using h L [x] L [x,x] hl (by simp) hl (by simp)
  by_cases hr : R = []
  · simpa [hr] using hh
  obtain ⟨a,c⟩ := h (L++[x]) R (L++[x,x]) R (by simp) hr (by simp) hr
  rw [sub_self] at a c
  exact ⟨(le_min hh.1 (min_le_left _ _)).trans a,c.trans (max_le hh.2 (le_max_left _ _))⟩

theorem ones_normalized (h : AxB F) (hn : F [unit] = 0) (hb : b F ≠ 0)
    {n : ℕ} (hm : 0 < n) : S F (ones n) = n := by
  let G : Score := fun X => F X / b F
  have hg : AxB G := by
    simpa [G,div_eq_mul_inv,mul_comm] using h.smul (b F)⁻¹
  exact val_ones hg (by simp [G,hn]) (div_self hb) hm

theorem rational_replacement (h : AxB F) (hn : F [unit] = 0) (ha : AxA F)
    (hb : b F ≠ 0) (hp : a F ≠ 0) {n N : ℕ} (hm : 0 < n) (hN : 0 < N)
    (x : W) (hx : x.val ^ (a F / b F) = (n:ℝ)/N) :
    let y : W := ⟨(N:ℝ) ^ (-(1:ℝ) / (a F / b F)), rpow_pos_of_pos (by positivity) _⟩
    F [x] = F (List.replicate n y) := by
  intro y
  have hN' : 0 < (N:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  have he : List.replicate n y = scale y (ones n) := by simp [scale,ones]
  have hx' := congrArg (logb 2) hx
  rw [logb_rpow_eq_mul_logb_of_pos x.property,logb_div hn'.ne' hN'.ne'] at hx'
  have hy : logb 2 y.val = (-(1:ℝ)/(a F / b F)) * logb 2 N :=
    logb_rpow_eq_mul_logb_of_pos hN'
  rw [he,h.scaleLaw hn ha y _ (ones_ne hm),hy,(axA_iff hn).mp ha x,
    S_log hb (ones n),ones_normalized h hn hb hm]
  field_simp at hx'
  rw [hx']
  field_simp
  ring

theorem rational_sum {I : Type} (h : AxB F) (hn : F [unit] = 0) (ha : AxA F)
    (hb : b F ≠ 0) (L : List I) (hl : L ≠ []) (x : I → W) (n : I → ℕ) (N : ℕ)
    (hx : ∀ i ∈ L, (x i).val ^ (a F / b F) = (n i:ℝ)/N) :
    S F (L.map x) = (L.map (fun i => (n i:ℝ)/N)).sum := by
  rw [((powers_of_axioms hn hb ha h) _ (by simp [hl])).1,powerSum,List.map_map]
  exact congrArg List.sum (List.map_congr_left hx)

end Info.Agg

namespace Info.Rank.Sharp
variable {I : Type} [Fintype I] {N : ℕ}

theorem z_sign (q : Law I) (hn : 0 < N) (s : Sorted (priority q N)) (r : ℝ) :
    let Z := Agg.zFinite (mu q hn) (massLaw (nu q hn s)) (1+r)
    (0 < r → 1 ≤ Z) ∧ (-1 < r → r < 0 → Z ≤ 1) := by
  let P := mu q hn
  let Q := massLaw (nu q hn s)
  have hp : ¬ Agg.singular P Q := fun ⟨i,_,e⟩ => ((nu q hn s).pos i).ne' e
  have hq : ¬ Agg.singular Q P := fun ⟨i,_,e⟩ => ((q.pair (aux hn)).pos i).ne' e
  have he : Agg.zExt P Q (1+r) = ↑(Agg.zFinite P Q (1+r)) := by simp [Agg.zExt,hp,hq]
  by_cases h : P = Q
  · have e := Agg.same Q (1+r)
    rw [h,e,← EReal.coe_one,EReal.coe_eq_coe_iff] at he
    change (0 < r → 1 ≤ Agg.zFinite P Q (1+r)) ∧
      (-1 < r → r < 0 → Agg.zFinite P Q (1+r) ≤ 1)
    rw [h,← he]
    simp
  constructor
  · intro hr
    have e := Agg.exterior (P:=P) (Q:=Q) (r:=1+r) (by linarith) h
    rw [he,← EReal.coe_one,EReal.coe_lt_coe_iff] at e
    exact e.le
  · intro hr hr'
    have e := Agg.interior (P:=P) (Q:=Q) (r:=1+r) (by linarith) (by linarith) h
    rw [he,← EReal.coe_one,EReal.coe_lt_coe_iff] at e
    exact e.le

end Info.Rank.Sharp
