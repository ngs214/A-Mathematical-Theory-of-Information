import Information.ScaleInteraction
import Information.ScaleCross

noncomputable section
open Finset
open scoped Classical
namespace Info.Scale

def pairChannel : Chan := ⟨Pair4,Point,four⟩
abbrev Perm4 := Equiv.Perm Point

theorem early_exists (σ : Perm4) (e : Pair4) :
    ∃ x ∈ e.val, ∀ y ∈ e.val, σ x ≤ σ y :=
  exists_min_image e.val σ (card_pos.mp (by rw [e.property];decide))

def early (σ : Perm4) (e : Pair4) := (early_exists σ e).choose

theorem early_rule (σ : Perm4) (e : Pair4) :
    early σ e ∈ e.val ∧ ∀ y ∈ e.val, σ (early σ e) ≤ σ y :=
  (early_exists σ e).choose_spec

def reverse4 : Perm4 ≃ Perm4 where
  toFun σ := σ.trans Fin.revPerm
  invFun σ := σ.trans Fin.revPerm.symm
  left_inv σ := by ext; simp
  right_inv σ := by ext; simp

theorem early_opp (σ : Perm4) (e : Pair4) :
    early σ e ≠ early (reverse4 σ) e := by
  intro h
  have he : e.val.card ≤ 1 := by
    apply card_le_one.mpr
    have hh (y : Point) (hy : y ∈ e.val) : early σ e = y := by
      apply σ.injective
      apply ((early_rule σ e).2 y hy).antisymm
      have hu := (early_rule (reverse4 σ) e).2 y hy
      rw [h]
      exact Fin.rev_le_rev.mp hu
    exact fun a ha b hb => (hh a ha).symm.trans (hh b hb)
  rw [e.property] at he
  omega

theorem ordered_pairs : Realizes pairChannel.W (Info.uniform Perm4) early := by
  intro e y
  change Pair4 at e
  change Point at y
  let p := Info.uniform Perm4
  let I (σ : Perm4) := if early σ e = y then p.p σ else 0
  have he (σ : Perm4) : I σ + I (reverse4 σ) =
      if y ∈ e.val then p.p σ else 0 := by
    have hp : p.p (reverse4 σ) = p.p σ := rfl
    have hc : e.val = {early σ e,early (reverse4 σ) e} := by
      symm
      exact eq_of_subset_of_card_le
        (insert_subset (early_rule _ _).1 (singleton_subset_iff.mpr (early_rule _ _).1))
        (by rw [e.property,card_pair (early_opp _ _)])
    by_cases h : early σ e = y
    · have h' : early (reverse4 σ) e ≠ y := (early_opp σ e).symm.trans_eq h
      simp [I,h,h',hc]
    by_cases h' : early (reverse4 σ) e = y
    · simp [I,h,h',hc,hp]
    simp [I,h,h',hc,Ne.symm h,Ne.symm h']
  have hh := sum_congr (s₁:=univ) rfl (fun σ _ => he σ)
  rw [sum_add_distrib,reverse4.sum_comp I,← ite_sum_zero,p.total] at hh
  have hl : (if y ∈ e.val then (1:ℝ)/2 else 0) = ∑ σ, I σ := by
    split_ifs at * <;> linarith
  apply hl.trans
  simp only [Law.map]
  apply sum_congr rfl
  intro σ _
  by_cases he : early σ e = y <;> simp [I,he,p]

theorem early_size (σ : Perm4) : (univ.image (early σ)).card ≤ 3 := by
  have hh : σ.symm 3 ∉ univ.image (early σ) := by
    intro h
    obtain ⟨e,_,he⟩ := mem_image.mp h
    have hk : ∀ i : Fin 4, 3 ≤ i → i = 3 := by decide
    have hd (x : Point) (hx : x ∈ e.val) : σ x = 3 :=
      hk _ (by simpa [he] using (early_rule σ e).2 x hx)
    have hc := (card_le_one (s:=e.val)).mpr (fun x hx y hy =>
      σ.injective ((hd _ hx).trans (hd _ hy).symm))
    rw [e.property] at hc
    omega
  have hi := card_le_card (show univ.image (early σ) ⊆ univ.erase (σ.symm 3) from
    fun x hx => mem_erase.mpr ⟨fun h => hh (h ▸ hx),mem_univ _⟩)
  simpa [Point] using hi

theorem pair_rank_lower (f : Pair4 → Point) (h : ∀ e, f e ∈ e.val) :
    3 ≤ (univ.image f).card := by
  let s := univ.image f
  have he : sᶜ.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    let e : Pair4 := ⟨{x,y},card_pair hxy⟩
    have hh := mem_image_of_mem f (mem_univ e)
    have hk : f e = x ∨ f e = y := by simpa [e] using h e
    rcases hk with he|he
    · exact (mem_compl.mp hx) (he ▸ hh)
    · exact (mem_compl.mp hy) (he ▸ hh)
  rw [card_compl,Fintype.card_fin] at he
  change 3 ≤ s.card
  omega

theorem pair_a : a pairChannel = 2 := by
  apply le_antisymm
  · by_contra! h
    have he : J 3 ≤ pairChannel := (lower_iff _ _).mpr h
    have hm := (err_zero _ _).mpr he
    rw [err,pm_loss,sub_eq_zero] at hm
    obtain ⟨e,d,hg⟩ := (pm_best pairChannel 3).1
    rw [hg,hit] at hm
    have hh := (eq_div_iff (Nat.cast_pos.mpr (3:ℕ+).pos).ne').mp hm
    have hu (y : pairChannel.Y) : (pairChannel.W (e (d y))).p y ≤ 1/2 := by
      simp only [pairChannel,four]
      split <;> norm_num
    have hi := sum_le_sum (s:=univ) (fun y _ => hu y)
    rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card pairChannel.Y = 4 by decide,← hh] at hi
    norm_num at hi
  · apply (lower_iff _ _).mp
    apply sim_pure splitPair whichHalf
    intro b k
    have he : ∀ b y, y ∈ (splitPair b).val → whichHalf y = b := by decide
    have hh (y : Point) : (if whichHalf y = k then (four (splitPair b)).p y else 0) =
        if b = k then (four (splitPair b)).p y else 0 := by
      by_cases hy : y ∈ (splitPair b).val
      · rw [he _ _ hy]
      simp [four,hy]
    have hc : (if b=k then (1:ℝ) else 0) = ∑ y, if whichHalf y=k then (four (splitPair b)).p y else 0 := by
      simp only [hh,← ite_sum_zero,Law.total]
    apply Eq.trans _ (Eq.trans hc _)
    · by_cases h : b = k <;> simp [J,idChan,Law.pure,h]
    · simp only [Law.map]
      apply sum_congr rfl
      intro y _
      by_cases h : whichHalf y = k <;> simp [pairChannel,h]

theorem pair_counts : a pairChannel = 2 ∧ r pairChannel = 3 ∧ b pairChannel = 3 := by
  have hb : b pairChannel ≤ 3 := (upper_iff _ _).mp
    (of_maps _ _ _ ordered_pairs (fun σ _ => by convert early_size σ using 3))
  have hr : 3 ≤ r pairChannel := by
    rw [← avg_const (opt pairChannel) 3]
    apply avg_mono
    intro f hf
    change Pair4 → Point at f
    have he (e : Pair4) : f e ∈ e.val := by
      have hh := support (opt_realizes pairChannel) hf e
      by_cases hu : f e ∈ e.val
      · exact hu
      simp [pairChannel,four,hu] at hh
    unfold rank
    have eq : (@image Pair4 Point (Classical.typeDecidableEq _) f univ) = univ.image f := by
      congr 2
      exact Subsingleton.elim _ _
    rw [eq]
    exact_mod_cast pair_rank_lower f he
  have hh := hr.trans (r_le_b _)
  have he : b pairChannel = 3 := hb.antisymm (by exact_mod_cast hh)
  refine ⟨pair_a,hr.antisymm' ?_,he⟩
  exact (r_le_b _).trans (by rw [he];norm_num)

theorem pair_tagged :
    {z | ∃ f, references.Cal f ∧ f (tag pairChannel 2) = z} = Set.Icc (4:ℝ) 6 ∧
    {z | ∃ f, M f ∧ f (tag pairChannel 2) = z} = Set.Icc (4:ℝ) 6 ∧
    ¬ J 5 ≤ tag pairChannel 2 ∧ ¬ tag pairChannel 2 ≤ J 5 := by
  obtain ⟨ha,hr,hb⟩ := pair_counts
  have ha' : (a (tag pairChannel 2)).val = 4 := by rw [a_tag,ha];rfl
  have hr' : r (tag pairChannel 2) = 6 := by rw [r_tag,hr];norm_num
  have hb' : b (tag pairChannel 2) = 6 := by
    apply le_antisymm
    · exact (upper_iff _ _).mp ((tag_mono 2 ((upper_iff _ _).mpr hb.le)).trans
        (tag_link 3 2).1)
    · have h := r_le_b (tag pairChannel 2)
      rw [hr'] at h
      exact_mod_cast h
  rw [exact_interval,additive_interval,ha',hr',hb',lower_iff,upper_iff,hb']
  have hh : ¬ (5:ℕ+) ≤ a (tag pairChannel 2) := by
    change ¬ 5 ≤ (a _).val
    rw [ha'];decide
  norm_num [hh]

end Info.Scale
