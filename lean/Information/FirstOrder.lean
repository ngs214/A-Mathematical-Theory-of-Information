import Information.ScaleRing
import Information.First
import Information.ScaleCodes
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Info.Scale
open Algebra

theorem err_mono {A B : Chan} (h : A ≤ B) (C : Chan) : err C A ≤ err C B := by
  have ht := triangle C B A
  rwa [(err_zero B A).mpr h,zero_add] at ht

theorem tag_err (A B : Chan) (n : ℕ+) : err (tag A n) (tag B n) ≤ err A B :=
  (err_mono (times_tag B n).2 _).trans
    ((err_anti (times_tag A n).1 _).trans (product_loss A B (J n)))

theorem tag_twice (A : Chan) (d e : ℕ+) : equiv (tag (tag A d) e) (tag A (d*e)) := by
  apply cls_eq.mp
  rw [tag_add,tag_add,tag_add,← mul_nsmul]
  rfl

theorem tag_link (m d : ℕ+) : equiv (tag (J m) d) (J (m*d)) := by
  have he (k : ℕ+) : equiv (tag (J 1) k) (J k) :=
    eqv_trans (eqv_symm (times_tag _ _)) (eqv_trans (times_comm _ _) (times_one _))
  exact eqv_trans ⟨tag_mono d (he m).2,tag_mono d (he m).1⟩
    (eqv_trans (tag_twice _ _ _) (he _))

theorem tag_link_err (m d : ℕ+) (B : Chan) : err (tag (J m) d) B = simErr B (m*d) :=
  le_antisymm (err_anti (tag_link m d).2 _) (err_anti (tag_link m d).1 _)

theorem bits_mul (m d : ℕ+) :
    bits (m*d).val = bits m.val + bits d.val := by
  change Real.logb 2 ((m.val*d.val : ℕ) : ℝ) = _
  rw [Nat.cast_mul,Real.logb_mul (Nat.cast_pos.mpr m.pos).ne' (Nat.cast_pos.mpr d.pos).ne']
  rfl

theorem First.trans {A B C : SeriesChan} (ab : First A B) (bc : First B C) : First A C := by
  obtain ⟨d,hd,he⟩ := ab
  obtain ⟨r,hr,hf⟩ := bc
  refine ⟨fun n => d n * r n,?_,?_⟩
  · unfold sublinear at *
    simpa only [bits_mul,add_div,zero_add] using hd.add hr
  · have h := hf.add he
    rw [zero_add] at h
    refine squeeze_zero (fun n => err_nn _ _) (fun n => ?_) h
    apply (err_anti (tag_twice (A n) (d n) (r n)).1 _).trans
    exact (triangle _ (tag (B n) (r n)) _).trans (add_le_add le_rfl (tag_err _ _ _))

theorem first_of_le {A B : SeriesChan} (h : ∀ n, B n ≤ A n) : First A B := by
  exact perfect (fun _ => 0) (by simp) (fun n => (h n).trans (one_tag (A n)).2)

theorem bits_le {d e : ℕ+} : bits d.val ≤ bits e.val ↔ d ≤ e := by
  rw [bits,bits,Real.logb_le_logb (by norm_num) (Nat.cast_pos.mpr d.pos)
    (Nat.cast_pos.mpr e.pos),Nat.cast_le]
  rfl

theorem bits_nonneg (m : ℕ+) : 0 ≤ bits m.val := by
  simpa [bits] using (bits_le (d := 1) (e := m)).mpr (show (1:ℕ+) ≤ m from m.pos)

theorem small_aux {A B : SeriesChan} :
    First A B ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ d : ℕ+,
      bits d.val / n + err (tag (A n) d) (B n) < ε := by
  constructor
  · rintro ⟨d,hd,he⟩ ε hε
    have h := Tendsto.add hd he
    rw [zero_add] at h
    exact (h.eventually (gt_mem_nhds hε)).mono fun n hn => ⟨d n,hn⟩
  · intro h
    let g (n : ℕ) (d : ℕ+) := bits d.val / n + err (tag (A n) d) (B n)
    have nn (n : ℕ) (d : ℕ+) : 0 ≤ g n d :=
      add_nonneg (div_nonneg (bits_nonneg d) (Nat.cast_nonneg _)) (err_nn _ _)
    have bd (n : ℕ) : BddBelow (Set.range (g n)) := ⟨0,by rintro _ ⟨d,rfl⟩;exact nn n d⟩
    let z (n : ℕ) := sInf (Set.range (g n))
    have hz : Tendsto z atTop (𝓝 0) := by
      apply tendsto_order.2
      constructor
      · intro a ha
        exact Eventually.of_forall fun n => ha.trans_le (le_csInf (Set.range_nonempty _)
          (by rintro _ ⟨d,rfl⟩; exact nn _ _))
      · intro a ha
        filter_upwards [h a ha] with n hn
        obtain ⟨d,hd⟩ := hn
        exact (csInf_le (bd n) (Set.mem_range_self d)).trans_lt hd
    have hex (n : ℕ) : ∃ d, g n d < z n + 1/((n:ℝ)+1) := by
      obtain ⟨x,⟨d,rfl⟩,hx⟩ := exists_lt_of_csInf_lt (Set.range_nonempty (g n))
        (show z n < z n + 1/((n:ℝ)+1) by exact lt_add_of_pos_right _ (by positivity))
      exact ⟨d,hx⟩
    choose d hd using hex
    have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hm := hz.add ht
    rw [zero_add] at hm
    refine ⟨d,squeeze_zero (fun n => div_nonneg (bits_nonneg _) (Nat.cast_nonneg _)) (fun n =>
      (le_add_of_nonneg_right (err_nn _ _)).trans (hd n).le) hm,?_⟩
    exact squeeze_zero (fun _ => err_nn _ _) (fun n =>
      (le_add_of_nonneg_left (div_nonneg (bits_nonneg _) (Nat.cast_nonneg _))).trans (hd n).le) hm
end Info.Scale
