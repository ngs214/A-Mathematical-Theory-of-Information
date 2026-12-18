import Information.AggRound
noncomputable section
open Filter Topology Real
namespace Info.Agg

variable {F : Score}

def pairOp (F : Score) (x y : W) : W := bits (F [x,y] / a F)

theorem repr (hn : F [unit] = 0) (ha : AxA F) (h : a F ≠ 0) (x y : W) :
    F [pairOp F x y] = F [x,y] := by
  rw [(axA_iff hn).mp ha,pairOp,log_bits,mul_div_cancel₀ _ h]

theorem binary_assoc (hn : F [unit] = 0) (ha : AxA F) (hb : AxB F) (h : a F ≠ 0) :
    ∀ x y z, pairOp F (pairOp F x y) z = pairOp F x (pairOp F y z) := by
  intro x y z
  have eq : ∀ A B : Block, A ≠ [] → B ≠ [] → F A = F B →
      ∀ L R, F (L++A++R) = F (L++B++R) :=
    fun A B k l e L R => le_antisymm (hb.order A B k l e.le L R) (hb.order B A l k e.ge L R)
  have k := eq _ _ (by simp) (by simp) (repr hn ha h x y) [] [z]
  have l := eq _ _ (by simp) (by simp) (repr hn ha h y z) [x] []
  simp only [List.nil_append,List.append_nil,List.cons_append] at k l
  exact congrArg (fun w => bits (w/a F)) (k.trans l.symm)

theorem binary_homogeneous (hn : F [unit] = 0) (ha : AxA F) (hb : AxB F) (h : a F ≠ 0)
    (x y t : W) : pairOp F (times t x) (times t y) = times t (pairOp F x y) := by
  have e : F [times t x,times t y] = F [x,y] + a F * logb 2 t.val :=
    hb.scaleLaw hn ha t [x,y] (by simp)
  rw [pairOp,e,add_div,mul_div_cancel_left₀ _ h,add_comm,bits_add,bits_log]
  rfl

theorem binary_continuous (hn : F [unit] = 0) (ha : AxA F) (hb : AxB F) :
    Continuous (fun p : W × W => pairOp F p.1 p.2) := by
  have hg : Continuous (fun x : W => F [x]) := by
    simp_rw [(axA_iff hn).mp ha]
    exact continuous_const.mul ((continuous_subtype_val.log (fun x => x.property.ne')).div_const _)
  have hf : Continuous (fun p : W × W => F [p.1,p.2]) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have h₁ := ((hg.comp continuous_fst).sub (continuous_const (y := F [p.1]))).continuousAt (x := p)
    have h₂ := ((hg.comp continuous_snd).sub (continuous_const (y := F [p.2]))).continuousAt (x := p)
    have hu := ((h₁.max h₂).add (continuousAt_const (y := F [p.1,p.2])))
    have hl := ((h₁.min h₂).add (continuousAt_const (y := F [p.1,p.2])))
    simp only [Function.comp_apply,sub_self,min_self,max_self,zero_add] at hu hl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    · exact fun x => (le_sub_iff_add_le.mp
        (hb [p.1] [p.2] [x.1] [x.2] (by simp) (by simp) (by simp) (by simp)).1)
    · exact fun x => (sub_le_iff_le_add.mp
        (hb [p.1] [p.2] [x.1] [x.2] (by simp) (by simp) (by simp) (by simp)).2)
  exact (continuous_const.rpow (hf.div_const (a F))
    (fun _ => Or.inl (show (2:ℝ) ≠ 0 by norm_num))).subtype_mk _

theorem log_doubling (p : ℝ) (A : List Pair) (ha : A ≠ []) :
    logb 2 (Z p (A.map (prod (two,unit)))) - logb 2 (Z p A) = p ∧
    logb 2 (Z p (A.map (prod (unit,two)))) - logb 2 (Z p A) = 1-p := by
  have e (x : Pair) : logb 2 (Z p (A.map (prod x))) - logb 2 (Z p A) = logb 2 (term p x) := by
    rw [Z_change,logb_mul (show 0 < term p x from mul_pos (rpow_pos_of_pos x.1.property p)
      (rpow_pos_of_pos x.2.property (1-p))).ne' (Z_pos _ ha).ne',add_sub_cancel_right]
  rw [e,e]
  simp [term,two,unit,logb_rpow (by norm_num : (0:ℝ)<2) (by norm_num)]

theorem sqrt_score (A : List Pair) :
    Z (1/2) A = (A.map (fun x => √(x.1.val*x.2.val))).sum := by
  unfold Z
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [term,show (1:ℝ)-1/2 = 1/2 by norm_num,← mul_rpow x.1.property.le x.2.property.le,
    sqrt_eq_rpow]

end Info.Agg
