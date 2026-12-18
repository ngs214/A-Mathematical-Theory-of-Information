import Information.Loss

noncomputable section
open Finset
open scoped Classical
namespace Info
variable {I Y S Z X U V : Type} [Fintype I] [Fintype Y] [Fintype S] [Fintype Z]
  [Fintype X] [Fintype U] [Fintype V]

def dot (F : X → U → ℝ) (C : Channel X U) := ∑ x, ∑ u, F x u * (C x).p u

def N [Nonempty U] (F : X → U → ℝ) := ∑ x, peak (F x)

def H [Nonempty I] [Nonempty U] (A : Channel I Y) (F : X → U → ℝ) :=
  peak fun r : Rule I Y X U => dot F (play A r)

theorem mixed_dot {R : Type} [Fintype R] (p : Law R) (C : R → Channel X U)
    (F : X → U → ℝ) : dot F (combine p C) = ∑ r, p.p r * dot F (C r) := by
  simp only [dot,combine,mul_sum]
  rw [sum_comm (f := fun r x => ∑ u, p.p r * (F x u * (C r x).p u))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem dot_map (F : X → U → ℝ) (C : Channel X V) (d : V → U) :
    dot F (fun x => (C x).map d) = dot (fun x v => F x (d v)) C := by
  unfold dot
  refine sum_congr rfl fun x _ => ?_
  simpa only [mul_comm] using Scale.push_avg (C x) d (F x)

theorem reward_row (p q : Law U) (t : ℝ) (f : U → ℝ)
    (h : ∀ u, 0 ≤ f u) (b : ℝ) (hb : 0 ≤ b) (hf : ∀ u, f u ≤ b)
    (ε : ℝ) (he : ∀ E, short t p q E ≤ ε) :
    (∑ u, f u * p.p u) - t * (∑ u, f u * q.p u) ≤ b * ε := by
  obtain ⟨E,hE⟩ := (short_max t p q).1
  apply le_trans _ (mul_le_mul_of_nonneg_left (hE.ge.trans (he E)) hb)
  rw [common_eq,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro u _
  rw [show f u * p.p u - t * (f u * q.p u) = f u * (p.p u - t*q.p u) by ring]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (h u)).trans
    (mul_le_mul_of_nonneg_right (hf u) (le_max_right _ _))

variable [Nonempty I] [Nonempty U]
theorem through {A : Channel I Y} {C : Channel X U} (F : X → U → ℝ)
    (hc : Sim A C) : dot F C ≤ H A F := by
  obtain ⟨p,hp⟩ := (sim_mix _ _).mp hc
  have he : dot F C = dot F (combine p (play A)) := by simp only [dot,hp]
  rw [he,mixed_dot]
  exact p.avg_le _ (le_peak _)

theorem H_attain (A : Channel I Y) (F : X → U → ℝ) :
    ∃ C : Channel X U, Sim A C ∧ H A F = dot F C := by
  obtain ⟨r,h⟩ := at_peak (fun r : Rule I Y X U => dot F (play A r))
  exact ⟨_,sim_pure r.1 r.2 (fun _ _ => rfl),h⟩

theorem H_scale (A : Channel I Y) (F : X → U → ℝ) (b : ℝ) (hb : 0 ≤ b) :
    H A (fun x u => b * F x u) = b * H A F := by
  have he (C : Channel X U) : dot (fun x u => b * F x u) C = b * dot F C := by
    simp only [dot,mul_assoc,mul_sum]
  apply le_antisymm
  · apply peak_le
    intro r
    rw [he]
    exact mul_le_mul_of_nonneg_left (le_peak (fun a : Rule I Y X U => dot F (play A a)) r) hb
  · obtain ⟨C,hc,h⟩ := H_attain A F
    rw [h,← he]
    exact through _ hc

theorem direct (F : X → U → ℝ) [Nonempty X] : H (idChan X) F = N F := by
  apply le_antisymm
  · apply peak_le
    intro r
    apply sum_le_sum
    intro x _
    simpa only [mul_comm] using (play (idChan X) r x).avg_le (F x) (le_peak _)
  · choose d hd using fun x => at_peak (F x)
    apply le_trans _ (le_peak (fun r : Rule X X X U => dot F (play (idChan X) r)) (id,d))
    apply sum_le_sum
    intro x _
    rw [hd]
    have hid (u : U) : (play (idChan X) (id,d) x).p u = if d x = u then 1 else 0 := by
      simp only [play,idChan,Law.map,Law.pure,id_eq]
      rw [sum_eq_single x]
      · simp
      · intro y _ h
        simp [Ne.symm h]
      · simp
    simp [hid,mul_ite]

def groupOut (B : Channel S Z) (d : Z → V) : Channel S V := fun s => (B s).map d
def restricted [Nonempty S] (V : Type) [Fintype V] [Nonempty V]
    (t : ℝ) (A : Channel I Y) (B : Channel S Z) :=
  peak (fun d : Z → V => loss t A (groupOut B d))

variable [Nonempty S] [Nonempty V]

theorem upper_by (A : Channel I Y) (t : ℝ) (ht : 0 ≤ t)
    (F : X → U → ℝ) (hF : ∀ x u, 0 ≤ F x u)
    (e : X → S) (d : V → U) (W : Channel S V) :
    dot F (fun x => (W (e x)).map d) - t * H A F ≤ N F * loss t A W := by
  obtain ⟨C,hc,he⟩ := (loss_game t A W).1
  have hs : Sim A (fun x => (C (e x)).map d) :=
    sim_trans hc (sim_pure e d (fun _ _ => rfl))
  apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (through F hs) ht) _)
  rw [dot_map,dot_map]
  unfold dot N
  rw [mul_sum,← sum_sub_distrib,sum_mul]
  refine sum_le_sum fun x _ => ?_
  exact reward_row _ _ t (fun v => F x (d v)) (fun _ => hF _ _)
    (peak (F x)) ((hF x (Classical.arbitrary U)).trans (le_peak _ _)) (fun _ => le_peak _ _)
    _ (fun E => (le_peak (test t W C) (e x,E)).trans_eq he)

theorem restricted_upper (A : Channel I Y) (B : Channel S Z) (t : ℝ) (ht : 0 ≤ t)
    (F : X → U → ℝ) (hF : ∀ x u, 0 ≤ F x u)
    (hk : Fintype.card U ≤ Fintype.card V) :
    H B F - t * H A F ≤ N F * restricted V t A B := by
  obtain ⟨⟨e,d⟩,h⟩ := at_peak (fun r : Rule S Z X U => dot F (play B r))
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hk
  let g := Function.invFun i
  have hg : Function.LeftInverse g i := Function.leftInverse_invFun i.injective
  have hN : 0 ≤ N F := sum_nonneg fun x _ =>
    (hF x (Classical.arbitrary U)).trans (le_peak _ _)
  let f := i ∘ d
  have hh := upper_by A t ht F hF e g (groupOut B f)
  have he : H B F = dot F (fun x => ((groupOut B f) (e x)).map g) := by
    refine h.trans ?_
    have hd : g ∘ f = d := funext fun _ => hg _
    simp only [dot,groupOut,play,Law.map_map,hd]
  rw [he]
  exact hh.trans (mul_le_mul_of_nonneg_left (le_peak (fun a : Z → V => loss t A (groupOut B a)) f) hN)
end Info
