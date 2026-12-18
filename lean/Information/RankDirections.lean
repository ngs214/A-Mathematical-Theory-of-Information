import Information.RankGrid

/-! P7 with the explicit hypothesis on the number of directions,
    without choosing any prior in the statement. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables
open scoped Classical Topology
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {L m : ℕ}

def full (X : Type) [Fintype X] [Nonempty X] : Law X :=
  normalize (fun _ => 1) (fun _ => one_pos) ‹_›

def direction (K : Channel X Y) (y z : Y) :=
  ∃ c : ℝ, 0 < c ∧ ∀ i, (K i).p y = c * (K i).p z

def directionsLe (K : Channel X Y) (m : ℕ) :=
  ∃ S : Finset Y, S.card ≤ m ∧
    ∀ y, (∃ i, 0 < (K i).p y) → ∃ z ∈ S, direction K y z

variable (p : Law X) (K : Channel X Y)

lemma direction_iff (y z : Y) (hy : 0 < mass p.mass K y) (hz : 0 < mass p.mass K z) :
    direction K y z ↔ posterior p.mass K y = posterior p.mass K z := by
  constructor
  · rintro ⟨c,hc,h⟩
    have he : mass p.mass K y = c * mass p.mass K z := by
      rw [mass,mass,mul_sum]
      exact sum_congr rfl fun i _ => by rw [h,mul_left_comm]
    funext i
    rw [posterior,posterior,h,he,mul_left_comm, mul_div_mul_left _ _ hc.ne']
  · intro he
    refine ⟨_, div_pos hy hz, fun i => ?_⟩
    rw [post_scale p K y i,post_scale p K z i,he,← mul_assoc,div_mul_cancel₀ _ hz.ne']

lemma dir_bound (h : directionsLe K m) : (suppPost p K).card ≤ m := by
  obtain ⟨S,hs,hS⟩ := h
  suffices suppPost p K ⊆ S.image (posterior p.mass K) from
    (card_le_card this).trans (card_image_le.trans hs)
  intro w hw
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  obtain ⟨y,_,rfl⟩ := mem_image.mp hw
  have hy : 0 < mass p.mass K y := by
    refine lt_of_le_of_ne (mass_nn (source_nn p) K y) ?_
    intro e
    have h := hw'.2
    simp [posterior,← e] at h
  obtain ⟨i,hi⟩ : ∃ i, 0 < (K i).p y := by
    by_contra! e
    have he : mass p.mass K y ≤ 0 :=
      sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (source_nn p _) (e j)
    exact hy.not_le he
  obtain ⟨z,hz,hc⟩ := hS y ⟨i,hi⟩
  have hz' : 0 < mass p.mass K z := by
    obtain ⟨c,hc,he⟩ := hc
    rw [he] at hi
    exact (mul_pos (p.pos i) (pos_of_mul_pos_right hi hc.le)).trans_le
      (mass_ge (source_nn p) K _ _)
  exact mem_image.mpr ⟨z,hz,((direction_iff p K y z hy hz').mp hc).symm⟩

omit [Fintype X] in
lemma dir_trivial : directionsLe K (Fintype.card Y) := by
  refine ⟨univ, le_of_eq card_univ,fun y _ => ⟨y, mem_univ _,1,one_pos,fun i => ?_⟩⟩
  exact (one_mul _).symm

variable (W : Channel X Z) [Nonempty X]

theorem finite_test (hm : 0 < m) (hK : directionsLe K m) (hW : directionsLe W m) :
    Equivalent Set.univ K W ↔ ∀ k : X → ℕ, ∑ i, k i = 2*m-1 →
      hell K (grid (2*m-1) k) = hell W (grid (2*m-1) k) :=
  hellinger_grid (full X) K W hm (dir_bound _ _ hK) (dir_bound _ _ hW)

lemma hell_complete :
    Equivalent Set.univ K W ↔ ∀ t : X → ℝ, (∀ i, 0 ≤ t i) → ∑ i, t i = 1 →
      hell K t = hell W t := by
  refine ⟨fun h t _ ht => hell_equiv K W h t ht (full X),fun h => ?_⟩
  let m := 1 + Fintype.card Y + Fintype.card Z
  have hd {B : Type} [Fintype B] (A : Channel X B) (hc : Fintype.card B ≤ m) :
      directionsLe A m := by
    obtain ⟨S,hs,hS⟩ := dir_trivial A
    exact ⟨S,hs.trans hc,hS⟩
  apply (finite_test K W (show 0 < m by unfold m; omega)
    (hd K (by unfold m; omega)) (hd W (by unfold m; omega))).mpr
  intro k hk
  exact h _ (fun i => by unfold grid; positivity) (grid_sum (by unfold m; omega) k hk)

end Info.Rank
