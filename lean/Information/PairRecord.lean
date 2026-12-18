import Information.Grouping
noncomputable section
open Finset
open scoped Classical
namespace Info.Mark

def small (x : Pair4) := x.val.min' (card_pos.mp (by rw [x.property];decide))
def large (x : Pair4) := x.val.max' (card_pos.mp (by rw [x.property];decide))
theorem record : ∀ x : Pair4, small x < large x ∧ x.val = {small x,large x} := by decide
theorem incomparable :
    ¬(∃ g : Point → Point, ∀ x, g (small x) = large x) ∧ ¬(∃ g : Point → Point, ∀ x, g (large x) = small x) := by
  have h : (∃ x y, small x = small y ∧ large x ≠ large y) ∧
      (∃ x y, large x = large y ∧ small x ≠ small y) := by decide
  obtain ⟨⟨x,y,he,hn⟩,⟨u,v,hg,hl⟩⟩ := h
  exact ⟨fun ⟨g,hg⟩ => hn ((hg x).symm.trans ((congrArg g he).trans (hg y))),
    fun ⟨f,hf⟩ => hl ((hf u).symm.trans ((congrArg f hg).trans (hf v)))⟩

theorem single_mark (g : Pair4 → Point) (h : ∀ E, g E ∈ E.val) :
    (∑ E, mark E (g E)) = N mark := by
  simp [mark,four,h,uniform,pairs,values.1]
  norm_num [show Nat.choose 4 2 = 6 from rfl]

theorem two_records : (∑ E, mark E (small E)) = N mark ∧ (∑ E, mark E (large E)) = N mark :=
  ⟨single_mark _ fun _ => min'_mem _ _,single_mark _ fun _ => max'_mem _ _⟩

def toss (x : Pair4) (b : Bool) := if b then large x else small x
theorem toss_law (x : Pair4) : ((uniform Bool).map (toss x)).p = (four x).p := by
  funext y
  have hn := (record x).1.ne
  have h : y ∈ x.val ↔ y = small x ∨ y = large x := by simp [(record x).2]
  by_cases hs : y = small x
  · subst y; norm_num [Law.map,uniform,toss,four,Fintype.sum_bool,h,Ne.symm hn]
  by_cases hl : y = large x
  · subst y; norm_num [Law.map,uniform,toss,four,Fintype.sum_bool,h,hn]
  simp [Law.map,uniform,toss,four,Fintype.sum_bool,h,hs,hl,Ne.symm hs,Ne.symm hl]

theorem no_recovery : ¬ ∃ g : Channel Point Pair4, ∀ x,
    (∑ y, (four x).p y * (g y).p x) = 1 := by
  rintro ⟨g,h⟩
  have he : ∑ x, ∑ y, (four x).p y * (g y).p x ≤ ∑ _y : Point, (1:ℝ)/2 := by
    rw [sum_comm]
    apply sum_le_sum
    intro y _
    conv_rhs => rw [show 1/2 = (1/2:ℝ)*∑ i, (g y).p i by rw [(g y).total,mul_one],mul_sum]
    apply sum_le_sum
    exact fun x _ => mul_le_mul_of_nonneg_right (by simp [four];split <;> norm_num) (Law.nonneg _ _)
  simp only [h,sum_const,card_univ,pairs,nsmul_eq_mul,Fintype.card_fin,Point] at he
  norm_num at he

def choose (r : Pair4 × Bool) (x : Pair4) : Fin 2 :=
  if (small r.1 ∈ x.val) ↔ (large r.1 ∈ x.val) then (if r.2 then 1 else 0)
  else if small r.1 ∈ x.val then 0 else 1
def name (r : Pair4 × Bool) (b : Fin 2) := if b = 0 then small r.1 else large r.1
def times (x : Pair4) (i : Point) :=
  (univ.filter fun r : Pair4 × Bool => name r (choose r x) = i).card
set_option maxHeartbeats 1000000 in
theorem counts : ∀ x i, times x i = if i ∈ x.val then 5 else 1 := by decide

def protocol := combine (uniform (Pair4 × Bool)) (fun r => play bit (choose r,name r))
theorem protocol_sim : Sim bit protocol :=
  ⟨Pair4 × Bool,inferInstance,uniform _,choose,name,fun _ _ => rfl⟩
theorem protocol_law (x : Pair4) (i : Point) :
    (protocol x).p i = if i ∈ x.val then 5/12 else 1/12 := by
  have h (r : Pair4 × Bool) : (play bit (choose r,name r) x).p i =
      if name r (choose r x) = i then 1 else 0 := by
    simp [play,bit,idChan,Law.pure,Law.map]
    rcases (show choose r x = 0 ∨ choose r x = 1 from by
      generalize choose r x = b;exact (by revert b;decide)) with he|he <;> simp [he]
  simp only [protocol,combine,h,uniform,Fintype.card_prod,pairs,Fintype.card_bool,mul_ite,
    mul_one,mul_zero,← sum_filter,sum_const,nsmul_eq_mul]
  change (times x i:ℝ) * _ = _
  rw [counts]
  split <;> norm_num
end Info.Mark
