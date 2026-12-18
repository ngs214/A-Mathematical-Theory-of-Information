import Information.ScaleDiverging

noncomputable section
open Finset Real Filter Topology Sum
open scoped Classical
namespace Info.Scale

def branches (a b : ℕ+) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :=
  plus (J a) (erasing b u hu)
def branchSeries (R S u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : SeriesChan := fun n =>
  branches (labels R n) (labels S n) u hu

variable (a b : ℕ+) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)

theorem pm_mono {A B : Chan} (h : A ≤ B) (m : ℕ+) : pm A m ≤ pm B m := by
  have he := err_anti h (J m)
  rw [err,err,pm_loss,pm_loss] at he
  linarith

theorem branch_lower : u ≤ pm (branches a b u hu) b :=
  (erasing_success b hu).trans (pm_mono ((plus_ge _ _).trans (plus_swap _ _)) _)

theorem branch_upper (m : ℕ+) :
    pm (branches a b u hu) m ≤ (a.val+1:ℝ)/m.val + u := by
  let A := branches a b u hu
  obtain ⟨e,d,he⟩ := (pm_best A m).1
  let g (y : A.Y) := (A.W (e (d y))).p y
  have h1 (y : A.Y) : g y ≤ 1 :=
    (single_le_sum (f:=(A.W (e (d y))).p) (fun z _ => Law.nonneg _ _) (mem_univ y)).trans_eq
      (Law.total _)
  have h2 (i : Fin m) : (∑ j : Fin b, (A.W (e i)).p (inr (inl j))) ≤ u := by
    generalize e i = x
    change Fin a ⊕ Fin b at x
    cases x with
    | inl k =>
      have he (j : Fin b) : (A.W (inl k)).p (inr (inl j)) = 0 :=
        lr (J a) (erasing b u hu) k (inl j)
      simpa [he] using hu.1
    | inr k =>
      have he (j : Fin b) : (A.W (inr k)).p (inr (inl j)) = if k=j then u else 0 :=
        (rr (J a) (erasing b u hu) k (inl j)).trans (reveals _ _ _ _)
      simp [he]
  have h3 : (∑ j : Fin b, g (inr (inl j))) ≤ m.val * u := by
    calc
      _ ≤ ∑ j : Fin b, ∑ i : Fin m, (A.W (e i)).p (inr (inl j)) := by
        exact sum_le_sum fun j _ => single_le_sum
          (f:=fun i => (A.W (e i)).p (inr (inl j))) (fun i _ => Law.nonneg _ _)
          (mem_univ (d (inr (inl j))))
      _ ≤ _ := by
        rw [sum_comm]
        simpa using sum_le_sum (s:=univ) (fun i _ => h2 i)
  have h4 : (∑ i : Fin a, g (inl i)) ≤ a.val := by
    simpa using sum_le_sum (s:=univ) (fun i : Fin a => fun _ => h1 (inl i))
  rw [he,hit,div_le_iff₀ (Nat.cast_pos.mpr m.pos),add_mul,
    div_mul_cancel₀ _ (Nat.cast_pos.mpr m.pos).ne']
  change (∑ y : Fin a ⊕ (Fin b ⊕ Unit), g y) ≤ _
  simp only [Fintype.sum_sum_type,Fintype.sum_unique]
  linarith [h1 (inr (inr ()))]

theorem branch_sim (hab : a ≤ b) : branches a b u hu ≤ J (2*b) := by
  apply of_maps _ _ _ (table_realizes (branches a b u hu).W)
  intro r _
  apply card_image_le.trans
  rw [card_univ]
  change Fintype.card (Fin a ⊕ Fin b) ≤ 2*b.val
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  change a.val ≤ b.val at hab
  omega

variable {R S : ℝ}
theorem branch_tx (hr : 0 ≤ R) (h : u < 1) :
    Ctx (branchSeries R S u hu) = (R:EReal) := by
  apply le_antisymm _ ((rate_references _ hr).1.mp
    (first_of_le fun n => plus_ge _ _))
  by_contra! he
  obtain ⟨s,hs,hs'⟩ := EReal.exists_between_coe_real he
  obtain ⟨q,hq,hq'⟩ := exists_between (EReal.coe_lt_coe_iff.mp hs)
  have ht := tx_of_first ((rate_references _ (hr.trans (hq.trans hq').le)).1.mpr hs'.le)
    (hr.trans (hq.trans hq').le) q (hr.trans hq.le) hq'
  have hd := ratio_zero (rate_labels hr) (rate_labels (hr.trans hq.le)) hq
  have hl := (hd.const_mul 2).add ht
  rw [mul_zero,zero_add] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds (sub_pos.mpr h))).exists
  have hb := branch_upper (labels R n) (labels S n) hu (labels q n)
  have hc : ((labels R n).val + 1:ℝ)/(labels q n).val ≤
      2*(((labels R n).val:ℝ)/(labels q n).val) := by
    rw [← mul_div_assoc]
    have hg : (1:ℝ) ≤ (labels R n).val := Nat.one_le_cast.mpr (labels R n).pos
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  rw [err,pm_loss] at hn
  change _ + (1-pm (branches (labels R n) (labels S n) u hu) (labels q n)) < 1-u at hn
  linarith

theorem branch_sim_rate (hr : 0 ≤ R) (hrs : R ≤ S) (h : 0 < u) :
    Csim (branchSeries R S u hu) = (S:EReal) := by
  have hs := hr.trans hrs
  apply le_antisymm
  · apply sim_cut.mp
    intro r hsr
    let k (n : ℕ) := 2 * labels S n
    have hl : Tendsto (rate k) atTop (𝓝 S) := by
      have hd := (tendsto_const_nhds (x:=bits ((2:ℕ+).val))).div_atTop
        (tendsto_natCast_atTop_atTop (R:=ℝ))
      have hh := hd.add (rate_labels hs)
      rw [zero_add] at hh
      exact hh.congr (fun n => (rate_mul (fun _ => 2) (labels S) n).symm)
    refine ⟨k,?_,hl.eventually (ge_mem_nhds hsr)⟩
    have he (n : ℕ) : err (J (k n)) (branchSeries R S u hu n) = 0 :=
      (err_zero _ _).mpr (branch_sim _ _ _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.floor_mono (mul_le_mul_of_nonneg_left hrs (Nat.cast_nonneg n)))))
    simp [simulate,he]
  · by_contra! he
    obtain ⟨q,hq,hq'⟩ := EReal.exists_between_coe_real he
    have hq0 := EReal.coe_le_coe_iff.mp
      ((EReal.coe_zero.le.trans (csim_nonnegative _)).trans hq.le)
    have hl := (ratio_zero (rate_labels hq0) (rate_labels hs)
      (EReal.coe_lt_coe_iff.mp hq')).add (show Tendsto _ _ _ from sim_labels hq)
    rw [zero_add] at hl
    obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds h)).exists
    have hb := code_lower (branchSeries R S u hu n) (labels S n) (labels q n)
    have hc := branch_lower (labels R n) (labels S n) hu
    change u ≤ pm (branchSeries R S u hu n) _ at hc
    change _ - _ ≤ err _ _ at hb
    linarith

end Info.Scale
