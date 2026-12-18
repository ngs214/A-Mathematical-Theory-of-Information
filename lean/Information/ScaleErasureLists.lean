import Information.ScalePrice

noncomputable section
open Finset Sum Filter Topology
open scoped Classical
namespace Info.Scale

variable (M d : ℕ+) (L : ℕ)
def coverLabels (e : Fin M → Fin d) (D : Fin d → Finset (Fin M)) :=
  univ.filter fun i => i ∈ D (e i)

theorem erase_list_cost {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (e : Fin M → Fin d) (D : Fin d ⊕ Unit → Finset (Fin M)) :
    listHit (erasing d u hu) e D =
      ((coverLabels M d e (D ∘ inl)).card * u + (D (inr ())).card * (1-u)) / M.val := by
  unfold listHit col
  congr 1
  change (∑ y : Fin d ⊕ Unit, ∑ i ∈ D y, ((erasing d u hu).W (e i)).p y) = _
  rw [Fintype.sum_sum_type]
  apply congrArg₂ (·+·)
  · rw [← nsmul_eq_mul,← sum_const,coverLabels,sum_filter]
    simp only [reveals]
    trans ∑ j : Fin d, ∑ i, if e i = j then (if i ∈ D (inl j) then u else 0) else 0
    · apply sum_congr rfl
      intro j _
      simp only [← sum_filter]
      congr 1
      ext i
      simp [and_comm]
    · rw [sum_comm]; simp
  · rw [Fintype.sum_unique]
    change (∑ i ∈ D (inr ()), ((erasing d u hu).W (e i)).p (inr ())) = _
    simp only [erases,sum_const,nsmul_eq_mul]

theorem cover_bound (e : Fin M → Fin d) (D : Fin d → Finset (Fin M))
    (h : ∀ i, (D i).card ≤ L) :
    (coverLabels M d e D).card ≤ min M.val (d.val*L) := by
  apply le_min ((card_le_univ _).trans_eq (Fintype.card_fin _))
  have hs : coverLabels M d e D ⊆ univ.biUnion D :=
    fun i hi => mem_biUnion.mpr ⟨e i,mem_univ _,(mem_filter.mp hi).2⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans
    ((sum_le_sum (s:=univ) (fun i _ => h i)).trans_eq (by simp)))

theorem cover_exact :
    ∃ (e : Fin M → Fin d) (D : Fin d → Finset (Fin M)),
      (∀ j, (D j).card ≤ L) ∧ (coverLabels M d e D).card = min M.val (d.val*L) := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s:=(univ:Finset (Fin M))) (n:=min M.val (d.val*L))
    (by simp)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=↥s) (β:=Fin d × Fin L)
    (by simp [hs])
  let e := Function.extend (Subtype.val : ↥s → Fin M) (Prod.fst ∘ f) (fun _ => (0:Fin d))
  let D (j : Fin d) := s.filter fun i => e i = j
  have he (i : ↥s) : e i.val = (f i).1 := Subtype.val_injective.extend_apply _ _ _
  have hd (j : Fin d) : (D j).card ≤ L := by
    let g (i : ↥(D j)) : ↥s := ⟨i.val,(mem_filter.mp i.property).1⟩
    have hh (i : ↥(D j)) : (f (g i)).1 = j :=
      (he (g i)).symm.trans (mem_filter.mp i.property).2
    have hi : Function.Injective (fun i : ↥(D j) => (f (g i)).2) := by
      intro i k h
      have h' := f.injective (Prod.ext ((hh i).trans (hh k).symm) h)
      exact Subtype.ext (congrArg (fun z : ↥s => z.val) h')
    simpa using Fintype.card_le_of_injective _ hi
  refine ⟨e,D,hd,le_antisymm (cover_bound M d L e D hd) ?_⟩
  rw [← hs]
  exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨hi,rfl⟩⟩)

theorem erasing_lists {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hl : L ≤ M.val) :
    lists (erasing d u hu) M L =
      u * min 1 (d.val * (L / (M.val:ℝ))) + (1-u)*(L / (M.val:ℝ)) := by
  have hm := Nat.cast_pos (α:=ℝ) |>.mpr M.pos
  have he :
      u * min 1 (d.val * (L / (M.val:ℝ))) + (1-u)*(L / (M.val:ℝ)) =
      ((min M.val (d.val*L):ℕ)*u + L*(1-u)) / M.val := by
    rw [Nat.cast_min,Nat.cast_mul,add_div,mul_comm _ u,mul_div_assoc, ← min_div_div_right hm.le,
      div_self hm.ne',mul_div_assoc]
    ring
  rw [he]
  apply le_antisymm
  · obtain ⟨e,h⟩ := (lists_best (erasing d u hu) M L).1
    let D := keep (erasing d u hu) e L
    rw [h,erase_list_cost]
    apply div_le_div_of_nonneg_right _ hm.le
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (cover_bound _ _ _ _ _ fun _ => keep_card _ _ _ _)) hu.1
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (keep_card _ _ _ _))
        (sub_nonneg.mpr hu.2)
  · obtain ⟨e,D,hd,hc⟩ := cover_exact M d L
    obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s:=(univ:Finset (Fin M))) (n:=L)
      (by simpa using hl)
    let g : Fin d ⊕ Unit → Finset (Fin M) := Sum.elim D (fun _ => s)
    have hg : ∀ y, (g y).card ≤ L := by rintro (j|j);exact hd j;exact hs.le
    apply le_trans _ ((lists_best _ _ _).2 e g hg)
    rw [erase_list_cost,show coverLabels M d e (g ∘ inl) = coverLabels M d e D from rfl,hc,
      show g (inr ()) = s by rfl,hs]

variable {n : ℕ} {K r : ℝ}

theorem threshold_erasing {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hn : 0 < n) (hr : 0 ≤ r) :
    threshold (erasing (powTwo n) u hu) K r n =
      u * min 1 ((powTwo n).val * (len (words K n) n r / ((words K n).val:ℝ))) +
      (1-u)*(len (words K n) n r / ((words K n).val:ℝ)) := by
  rw [threshold_eq _ hn]
  exact erasing_lists _ _ _ hu (Nat.cast_le (α:=ℝ) |>.mp <|
    (div_le_one (Nat.cast_pos.mpr (words K n).pos)).mp ((frac_len _ _ _).trans (frac_one n hr)))

def halfSeries : SeriesChan := fun n =>
  erasing (powTwo n) (1/2) (by constructor <;> norm_num)

theorem half_success (n : ℕ) (m : ℕ+) :
    pm (halfSeries n) m =
      (min 1 (((powTwo n).val:ℝ)/m.val) + 1/m.val)/2 := by
  rw [← (list_endpoints _ _).2.2,halfSeries,erasing_lists _ _ _ _ m.pos,Nat.cast_one,
    ← mul_div_assoc,mul_one]
  ring

theorem half_finite (n : ℕ) (m : ℕ+) :
    pm (halfSeries n) m ≤ (1+1/(m.val:ℝ))/2 ∧
    (1+1/((2:ℝ)^n))/2 - m.val/(2:ℝ)^n ≤ simErr (halfSeries n) m ∧
    halfSeries n ≤ J (powTwo n) := by
  refine ⟨?_,?_,of_maps _ _ _ (table_realizes _) (fun f _ => card_image_le.trans ?_)⟩
  · rw [half_success]
    exact div_le_div_of_nonneg_right (add_le_add (min_le_left _ _) le_rfl) zero_le_two
  · have he := code_lower (halfSeries n) (powTwo n) m
    rw [half_success,div_self (Nat.cast_pos.mpr (powTwo n).pos).ne',min_self] at he
    simpa [powTwo] using he
  · rw [card_univ]
    exact (Fintype.card_fin _).le

theorem half_rates : Ctx halfSeries = 0 ∧ Csim halfSeries = 1 := by
  have hz : Tendsto (rate (fun _ => 1)) atTop (𝓝 0) := by
    rw [← show labels 0 = fun _ => (1:ℕ+) by funext n;apply PNat.eq;simp [labels,powTwo]]
    exact rate_labels le_rfl
  have h1 : Tendsto (rate powTwo) atTop (𝓝 1) := by
    rw [← show labels 1 = powTwo by funext n;simp [labels]]
    exact rate_labels zero_le_one
  constructor
  · apply le_antisymm _ (ctx_nonnegative halfSeries)
    apply le_of_not_gt
    intro h
    obtain ⟨s,hs,hs'⟩ := EReal.exists_between_coe_real h
    have hs0 := EReal.coe_lt_coe_iff.mp (EReal.coe_zero.trans_lt hs)
    have hh := success_tx hs0.le (rate_labels hs0.le) hs'
    have hd := ratio_zero hz (rate_labels hs0.le) hs0
    have hc := le_of_tendsto_of_tendsto' (hh.const_mul 2)
      (hd.const_add 1) (fun n => show 2*pm (halfSeries n) (labels s n) ≤
      1+((1:ℕ+).val:ℝ)/(labels s n).val from by
        have ht := (half_finite n (labels s n)).1
        norm_num at ht ⊢
        linarith)
    linarith
  · apply le_antisymm
    · rw [← EReal.coe_one]
      apply sim_cut.mp
      intro t ht
      refine ⟨powTwo,?_,h1.eventually (ge_mem_nhds ht)⟩
      have he (n : ℕ) : err (J (powTwo n)) (halfSeries n) = 0 :=
        (err_zero _ _).mpr (half_finite n 1).2.2
      simp [simulate,he]
    · apply le_of_not_gt
      intro he
      have ht := success_sim h1 (he.trans_eq EReal.coe_one.symm)
      obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
      exact not_le_of_gt hn (erasing_success _ _)

theorem half_threshold (hk : 1 < K) (hr : 0 < r) :
    Tendsto (rankTail halfSeries K r) atTop (𝓝 (if r ≤ 1 then 1/2 else 0)) := by
  have hf : Tendsto (frac · r) atTop (𝓝 0) := by
    simpa [labels,powTwo] using frac_decay le_rfl hr
  split
  · next h =>
    have he := (hf.const_mul (1/2)).const_add (1/2)
    rw [mul_zero,add_zero] at he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      have hs : words r n ≤ powTwo n := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show ⌈(n:ℝ)*r⌉₊ ≤ n from Nat.ceil_le.mpr
          (mul_le_of_le_one_right (Nat.cast_nonneg n) h))
      exact (erasing_success _ _).trans ((pm_antitone (halfSeries n) hs).trans
        (rank_lower _ hn (h.trans hk.le)))
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      rw [rankTail,halfSeries,threshold_erasing _ hn hr.le]
      have hg := frac_len (words K n) n r
      apply add_le_add
      · exact mul_le_of_le_one_right (by norm_num) (min_le_left _ _)
      · rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
        exact mul_le_mul_of_nonneg_left hg (by norm_num)
  · next h =>
    have hd : Tendsto (fun n => ((powTwo n).val:ℝ)*frac n r) atTop (𝓝 0) := by
      simpa [labels] using frac_decay zero_le_one (not_le.mp h)
    have he := (hd.const_mul (1/2)).add (hf.const_mul (1/2))
    rw [mul_zero,add_zero] at he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun n => (rankTail_unit _ _ _ _).1)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [rankTail,halfSeries,threshold_erasing _ hn hr.le]
    have hg := frac_len (words K n) n r
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
    exact add_le_add (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))) (by norm_num))
      (mul_le_mul_of_nonneg_left hg (by norm_num))
end Info.Scale
