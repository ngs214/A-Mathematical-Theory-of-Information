import Information.Dual
noncomputable section
open Finset
open scoped Classical
namespace Info
variable {I Y S Z X U V : Type} [Fintype I] [Fintype Y] [Fintype S] [Fintype Z]
  [Fintype X] [Fintype U] [Fintype V] [Nonempty S] [Nonempty I] [Nonempty X]
  [Nonempty U] [Nonempty V]

def joint (p : Law (X × U)) (x : X) (u : U) := p.p (x,u)

theorem prior_pos (p : Law (X × U)) : 0 < N (joint p) := by
  have hb : (1:ℝ) ≤ Fintype.card U * N (joint p) := by
    rw [← p.total,Fintype.sum_prod_type,N,mul_sum]
    refine sum_le_sum fun x _ => ?_
    calc
      _ ≤ ∑ _u : U, peak (joint p x) := sum_le_sum fun u _ => le_peak (joint p x) u
      _ = _ := by simp
  by_contra! he
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (Fintype.card U)) he]

def guessGap (t : ℝ) (A : Channel I Y) (B : Channel S Z) (p : Law (X × U)) :=
  max (H B (joint p) - t * H A (joint p)) 0 / N (joint p)

theorem guess_upper (t : ℝ) (ht : 0 ≤ t) (A : Channel I Y) (B : Channel S Z)
    (p : Law (X × U)) (hk : Fintype.card U ≤ Fintype.card V) :
    guessGap t A B p ≤ restricted V t A B := by
  apply (div_le_iff₀ (prior_pos p)).mpr
  rw [mul_comm (restricted V t A B)]
  exact max_le (restricted_upper A B t ht _ (fun x u => p.nonneg (x,u)) hk)
    (mul_nonneg (prior_pos p).le (restrict_nn V t A B))

theorem decision_upper (t : ℝ) (ht : 0 ≤ t) (A : Channel I Y) (B : Channel S Z)
    (D : Task X U) (hk : Fintype.card U ≤ Fintype.card V) :
    H B D.matrix - t * H A D.matrix ≤ restricted V t A B :=
  (restricted_upper A B t ht _ D.nonneg hk).trans
    (mul_le_of_le_one_left (restrict_nn V t A B) D.norm)

theorem scale_N (F : X → U → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    N (fun x u => c * F x u) = c * N F := by
  rw [N,N,mul_sum]
  refine sum_congr rfl fun x _ => le_antisymm
    (peak_le _ fun i => mul_le_mul_of_nonneg_left (le_peak (F x) i) hc) ?_
  obtain ⟨i,h⟩ := at_peak (F x)
  rw [h]
  exact le_peak (fun u => c * F x u) i

theorem constant_gap (A : Channel I Y) (B : Channel S Z) (x : X) (u : U) :
    H B (joint (Law.pure (x,u))) - H A (joint (Law.pure (x,u))) = 0 := by
  have he {J K : Type} [Fintype J] [Fintype K] [Nonempty J] (W : Channel J K) :
      H W (joint (Law.pure (x,u))) = 1 := by
    let F := joint (Law.pure (x,u))
    have hd (C : Channel X U) : dot F C = (C x).p u := by
      rw [dot,← Fintype.sum_prod_type (fun z : X × U => F z.1 z.2 * (C z.1).p z.2)]
      simp [F,joint,Law.pure,ite_mul]
    apply le_antisymm
    · apply peak_le
      intro r
      rw [hd]
      exact (single_le_sum (f := (play W r x).p) (fun j _ => Law.nonneg _ _) (mem_univ u)).trans_eq
        (Law.total _)
    · let r : Rule J K X U := (fun _ => Classical.arbitrary J, fun _ => u)
      apply le_trans _ (le_peak (fun r : Rule J K X U => dot F (play W r)) r)
      rw [hd]
      simp [play,Law.map,r,Law.total]
  rw [he,he,sub_self]

theorem guess_witness (V : Type) [Fintype V] [Nonempty V] (t : ℝ)
    (A : Channel I Y) (B : Channel S Z) :
    ∃ p : Law (S × V), restricted V t A B ≤ guessGap t A B p := by
  obtain ⟨D,hD⟩ := restrict_witness V t A B
  let F := D.matrix
  let z := ∑ a : S × V, F a.1 a.2
  have hz : 0 ≤ z := sum_nonneg fun _ _ => D.nonneg _ _
  rcases hz.eq_or_lt with h|h
  · have he : F = fun _ _ => 0 := by
      funext x u
      exact le_antisymm ((single_le_sum (f := fun a : S × V => F a.1 a.2)
        (fun _ _ => D.nonneg _ _) (mem_univ (x,u))).trans_eq h.symm) (D.nonneg x u)
    have h0 {J K : Type} [Fintype J] [Fintype K] [Nonempty J] (W : Channel J K) :
        H W F = 0 := by
      obtain ⟨C,_,hc⟩ := H_attain W F
      rw [hc,he]
      simp [dot]
    let p := Law.pure (Classical.arbitrary (S × V))
    refine ⟨p,le_trans hD ?_⟩
    change H B F - t * H A F ≤ _
    rw [h0,h0,mul_zero,sub_zero]
    exact div_nonneg (le_max_right _ _) (prior_pos p).le
  · let c := z⁻¹
    have hc := inv_pos.mpr h
    let p : Law (S × V) := ⟨fun a => c * F a.1 a.2,
      fun a => mul_nonneg hc.le (D.nonneg _ _),by rw [← mul_sum]; exact inv_mul_cancel₀ h.ne'⟩
    refine ⟨p,(le_div_iff₀ (prior_pos p)).mpr ?_⟩
    apply le_trans _ (le_max_left _ _)
    have hj : joint p = fun x u => c * F x u := rfl
    rw [hj,scale_N F c hc.le,H_scale B F c hc.le,H_scale A F c hc.le]
    calc
      _ ≤ restricted V t A B * (c*1) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left D.norm hc.le) (restrict_nn _ _ _ _)
      _ = c * restricted V t A B := by ring
      _ ≤ c * (H B F - t * H A F) := mul_le_mul_of_nonneg_left hD hc.le
      _ = _ := by ring

/-- Maximum over all finite observations/answer alphabets, attained already at S,V. -/
theorem operational (V : Type) [Fintype V] [Nonempty V] (t : ℝ) (ht : 0 < t)
    (A : Channel I Y) (B : Channel S Z) :
    (∀ (X U : Type) [Fintype X] [Fintype U] [Nonempty X] [Nonempty U],
      Fintype.card U ≤ Fintype.card V →
      (∀ D : Task X U, H B D.matrix - t * H A D.matrix ≤ restricted V t A B) ∧
      (∀ p : Law (X × U), guessGap t A B p ≤ restricted V t A B)) ∧
    (∃ D : Task S V, H B D.matrix - t * H A D.matrix = restricted V t A B) ∧
    (∃ p : Law (S × V), guessGap t A B p = restricted V t A B) := by
  obtain ⟨D,hD⟩ := restrict_witness V t A B
  obtain ⟨p,hp⟩ := guess_witness V t A B
  exact ⟨fun _ _ _ _ _ _ hk => ⟨fun d => decision_upper t ht.le A B d hk,
    fun q => guess_upper t ht.le A B q hk⟩,
    ⟨D,le_antisymm (decision_upper t ht.le A B D le_rfl) hD⟩,
    ⟨p,le_antisymm (guess_upper t ht.le A B p le_rfl) hp⟩⟩

theorem unit_price (V : Type) [Fintype V] [Nonempty V]
    (A : Channel I Y) (B : Channel S Z) :
    (∀ (X U : Type) [Fintype X] [Fintype U] [Nonempty X] [Nonempty U],
      Fintype.card U ≤ Fintype.card V → ∀ p : Law (X × U),
      (H B (joint p) - H A (joint p)) / N (joint p) ≤ restricted V 1 A B) ∧
    (∃ p : Law (S × V), (H B (joint p) - H A (joint p)) / N (joint p) = restricted V 1 A B) := by
  constructor
  · intro X U fX fU nX nU hk p
    apply le_trans _ (guess_upper 1 zero_le_one A B p hk)
    unfold guessGap
    rw [one_mul]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (prior_pos p).le
  · obtain ⟨p,hp⟩ := (operational V 1 one_pos A B).2.2
    unfold guessGap at hp
    rw [one_mul] at hp
    rcases le_total 0 (H B (joint p) - H A (joint p)) with h|h
    · rw [max_eq_left h] at hp
      exact ⟨p,hp⟩
    · rw [max_eq_right h,zero_div] at hp
      refine ⟨Law.pure (Classical.arbitrary S, Classical.arbitrary V),?_⟩
      rw [constant_gap,zero_div,hp]
end Info
