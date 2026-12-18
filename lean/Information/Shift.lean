import Information.FirstOrder
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Info.Scale

theorem partial_code (A : Chan) (m j : ℕ+) (e : Fin m → A.X) (d : A.Y → Fin m)
    (s : Finset (Fin m)) :
    (∑ y, if d y ∈ s then (A.W (e (d y))).p y else 0) ≤
      s.card * pm A j + (1 - pm A j) * (j.val - 1 : ℝ) := by
  have hu := (pm_unit A j).2
  rcases lt_or_ge s.card j.val with h|h
  · have ht : (s.card : ℝ) ≤ j.val - 1 := by
      rw [le_sub_iff_add_le]; exact_mod_cast h
    calc
      _ = ∑ i ∈ s, ∑ y, if d y = i then (A.W (e i)).p y else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        simp
      _ ≤ ∑ _i ∈ s, (1:ℝ) := by
        apply sum_le_sum
        intro i _
        rw [← sum_filter]
        exact Law.mass_le _ _
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul,mul_one]
        nlinarith
  · let k : ℕ+ := ⟨s.card,j.pos.trans_le h⟩
    let a : (↥s) ≃ Fin k := Fintype.equivFinOfCardEq (Fintype.card_coe s)
    let enc (i : Fin k) := e (a.symm i).val
    let dec (y : A.Y) : Fin k := if hy : d y ∈ s then a ⟨d y,hy⟩ else 0
    have he := ((pm_best A k).2 enc dec).trans (pm_antitone A (show j ≤ k from h))
    unfold hit at he
    rw [div_le_iff₀ (Nat.cast_pos.mpr k.pos),mul_comm] at he
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu)
      (sub_nonneg.mpr (by exact_mod_cast j.pos : (1:ℝ) ≤ j.val))))
    apply le_trans _ he
    apply sum_le_sum
    intro y _
    by_cases hy : d y ∈ s
    · simp [dec,enc,hy]
    · rw [if_neg hy]
      exact Law.nonneg _ _

theorem shift_upper (A : Chan) (M d j : ℕ+) :
    pm (tag A d) M ≤ pm A j + (1-pm A j) * (d.val * (j.val - 1 : ℝ) / M.val) := by
  obtain ⟨e,g,he⟩ := (pm_best (tag A d) M).1
  let s (b : Fin d) := univ.filter (fun x : Fin M => (e x).2 = b)
  have sc : ∑ b, ((s b).card:ℝ) = M.val := by
    have hs : ∑ b, (s b).card = M.val := by
      simpa [s] using sum_card_fiberwise_eq_card_filter univ univ (fun x : Fin M => (e x).2)
    exact_mod_cast hs
  have h (b : Fin d) : (∑ y : A.Y, ((tag A d).W (e (g (y,b)))).p (y,b)) ≤
      (s b).card * pm A j + (1-pm A j) * (j.val-1:ℝ) := by
    apply le_trans _ (partial_code A M j (fun x => (e x).1) (fun y => g (y,b)) (s b))
    apply sum_le_sum
    intro y _
    generalize g (y,b) = i
    have heq := tag_law A d (e i).1 (e i).2 y b
    simp only [Prod.mk.eta] at heq
    rw [heq]
    by_cases h : (e i).2 = b <;> simp [s,idChan,Law.pure,h]
  rw [he,hit,div_le_iff₀ (Nat.cast_pos.mpr M.pos)]
  change (∑ y : A.Y × Fin d, ((tag A d).W (e (g y))).p y) ≤ _
  rw [Fintype.sum_prod_type,sum_comm]
  apply (sum_le_sum (fun b _ => h b)).trans
  rw [sum_add_distrib,← sum_mul,sc,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  have hp := (Nat.cast_pos (α := ℝ)).mpr M.pos
  apply le_of_eq
  field_simp
  ring

theorem shift_lower (A : Chan) (M d j : ℕ+) (h : M.val ≤ j.val*d.val) :
    pm A j ≤ pm (tag A d) M := by
  have ht := (err_mono (label_capacity j d M (by rwa [mul_comm])) (tag A d)).trans
    (tag_err A (J j) d)
  unfold err at ht
  rw [pm_loss,pm_loss] at ht
  linarith

theorem err_of_shift (A : Chan) (M d j : ℕ+) :
    err A (J j) ≤ err (tag A d) (J M) + ((d*j).val:ℝ) / M.val := by
  unfold err
  rw [pm_loss,pm_loss]
  have hu := shift_upper A M d j
  have hp := (pm_unit A j).1
  have h1 : 0 ≤ (j.val:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast j.pos)
  have h2 : 0 ≤ (d.val:ℝ) * (j.val - 1 : ℝ) / M.val := by positivity
  have h3 : (d.val:ℝ) * (j.val-1:ℝ) / M.val ≤ ((d*j).val:ℝ) / M.val := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    change _ ≤ ((d.val*j.val : ℕ) : ℝ)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [mul_nonneg hp h2]

end Info.Scale
