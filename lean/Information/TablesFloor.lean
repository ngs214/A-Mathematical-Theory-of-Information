import Information.TablesTilt
noncomputable section
open Finset Real
open scoped Classical
namespace Info.Tables.RegularFaces

variable {X Z : Type} [Fintype X] {S : Z → Set X} {d : ℕ} [NeZero d] (H : RegularFaces S d)

omit [NeZero d] in
theorem balance (g : X → ZMod d) : (∑ F ∈ H.faces, ∑ x ∈ F, g x) = 0 := by
  have e (F : Finset X) : ∑ x ∈ F, g x = ∑ x : X, if x ∈ F then g x else 0 := by
    rw [← sum_filter]
    simp
  simp only [e]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  by_cases hx : x ∈ H.core
  · rw [← sum_filter,sum_const,H.degree _ hx,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  apply sum_eq_zero
  intro F hf
  exact if_neg (fun h => hx (H.inside hf h))

omit [NeZero d] in
theorem no_labels (g : X → ZMod d)
    (he : ∀ F ∈ H.faces, ∑ x ∈ F, g x = H.charge F) : False := by
  haveI : Fact (1 < d) := ⟨H.large⟩
  have k := H.balance g
  rw [sum_congr rfl he,show H.charge = fun F => if F = H.hasFace.choose then (1:ZMod d) else 0
    from rfl,sum_ite_eq',if_pos H.hasFace.choose_spec] at k
  exact one_ne_zero k

omit [Fintype X] in
theorem floor_sum {r : ℝ} (hr : 1 < r) (p : X → ℝ) (hp : ∀ x ∈ H.core, 0 < p x)
    {i : Z} (t : H.Answer (S i)) (b : ℝ)
    (he : ∀ x ∈ S i, p x = b * r^(level (t.val x)).val)
    {F : Finset X} (hf : F ∈ H.faces) (hi : H.core ∩ S i = (F : Set X)) :
    (∑ x ∈ F, ((⌊logb r (p x)⌋ : ℤ) : ZMod d)) = H.charge F := by
  have hs : (F : Set X) ⊆ S i := by rw [← hi];exact Set.inter_subset_right
  have hh : F.Nonempty := card_pos.mp (by rw [H.size F hf];exact NeZero.pos _)
  obtain ⟨a,ha⟩ := hh
  have hb := hp a (H.inside hf ha)
  rw [he a (hs ha)] at hb
  have k : 0 < b := pos_of_mul_pos_left hb (pow_nonneg (one_pos.trans hr).le _)
  have eq (x : X) (hx : x ∈ F) : ((⌊logb r (p x)⌋ : ℤ) : ZMod d) =
      ((⌊logb r b⌋ : ℤ) : ZMod d) + (t.val x).1 := by
    rw [he x (hs hx),logb_mul k.ne' (pow_pos (one_pos.trans hr) _).ne',
      logb_pow,logb_self_eq_one hr,mul_one,Int.floor_add_natCast,
      Int.cast_add,Int.cast_natCast,level_mod]
  rw [sum_congr rfl eq,sum_add_distrib,sum_const,H.size _ hf,nsmul_eq_mul,
    ZMod.natCast_self,zero_mul,zero_add]
  exact t.property.2 F hf hs

theorem inconsistent {r : ℝ} (hr : 1 < r) (p : X → ℝ)
    (hp : ∃ a ∈ H.core, 0 < p a)
    (he : ∀ i, ∃ t : H.Answer (S i), ∃ b : ℝ,
      ∀ x ∈ S i, p x = b * r^(level (t.val x)).val) : False := by
  obtain ⟨a,ha,hp⟩ := hp
  have k : ∀ x ∈ H.core, 0 < p x := by
    intro x hx
    have R := H.connected a ha x hx
    clear hx
    induction R with
    | start => exact hp
    | @step u v prev e h ih =>
      obtain ⟨i,hi,hj⟩ := e
      obtain ⟨t,b,hb⟩ := he i
      rw [hb u hi] at ih
      rw [hb v hj]
      have hr' := one_pos.trans hr
      exact mul_pos (pos_of_mul_pos_left ih (pow_nonneg hr'.le _)) (pow_pos hr' _)
  refine H.no_labels (fun x => (⌊logb r (p x)⌋ : ℤ)) ?_
  intro F hf
  obtain ⟨i,hi⟩ := H.occurs F hf
  obtain ⟨t,b,hb⟩ := he i
  exact H.floor_sum hr p k t b hb hf hi

omit [Fintype X] in
theorem core_nonempty : H.core.Nonempty := by
  obtain ⟨F,hf⟩ := H.hasFace
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.card by rw [H.size F hf];exact NeZero.pos _)
  exact ⟨x,H.inside hf hx⟩

theorem impossible {r : ℝ} (hr : 1 < r) : ¬ Admits S (H.channel (one_pos.trans hr)) := by
  rintro ⟨U,inst,K,hk⟩
  obtain ⟨x,hx⟩ := H.core_nonempty
  obtain ⟨u,hu⟩ := some_pos (K x)
  apply H.inconsistent hr (fun y => (K y).p u) ⟨x,hx,hu⟩
  intro i
  obtain ⟨D,E,he⟩ := coupling (hk i)
  obtain ⟨t,ht⟩ := some_pos (D u)
  refine ⟨t,(E t).p u * (H.uniform i).p t / (priceMean d r * (D u).p t),fun y hy => ?_⟩
  have k := he y hy u t
  rw [H.row _ hy,← eq_div_iff ht.ne'] at k
  rw [k]
  ring

end Info.Tables.RegularFaces
