import Information.ScaleContinuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Scale

def ByOrder (p x y : ℝ) := (1 < p → x ≤ y) ∧ (p < 1 → y ≤ x)

variable {p a b c d : ℝ}

theorem ByOrder.trans (h : ByOrder p a b) (k : ByOrder p b c) : ByOrder p a c :=
  ⟨fun l => (h.1 l).trans (k.1 l),fun l => (k.2 l).trans (h.2 l)⟩

theorem ByOrder.antisymm (h : ByOrder p a b) (k : ByOrder p b a) (hp : p ≠ 1) : a = b := by
  rcases lt_or_gt_of_ne hp with l|l
  · exact (k.2 l).antisymm (h.2 l)
  · exact (h.1 l).antisymm (k.1 l)

theorem ByOrder.add (h : ByOrder p a b) (k : ByOrder p c d) : ByOrder p (a+c) (b+d) :=
  ⟨fun l => add_le_add (h.1 l) (k.1 l), fun l => add_le_add (h.2 l) (k.2 l)⟩

theorem ByOrder.mul (h : ByOrder p a b) (hc : 0 ≤ c) : ByOrder p (c*a) (c*b) :=
  ⟨fun l => mul_le_mul_of_nonneg_left (h.1 l) hc,
    fun l => mul_le_mul_of_nonneg_left (h.2 l) hc⟩

theorem ByOrder.sum {X : Type} [Fintype X] {f g : X → ℝ} (h : ∀ x, ByOrder p (f x) (g x)) :
    ByOrder p (∑ x, f x) (∑ x, g x) :=
  ⟨fun l => sum_le_sum fun x _ => (h x).1 l,fun l => sum_le_sum fun x _ => (h x).2 l⟩

variable (A : Chan) (P : Law A.X)

theorem Dp_pos (p : ℝ) : 0 < Dp A p := rpow_pos_of_pos zero_lt_two _

theorem psi_rpow (hp : 0 < p) (hne : p ≠ 1) :
    Psi A P p = ((2:ℝ)^Ip A P p)^(1-1/p) := by
  rw [← rpow_mul zero_le_two,Ip,if_neg hne, mul_right_comm,show p/(p-1)*(1-1/p) = 1 by
    field_simp [sub_ne_zero.mpr hne]
    <;> ring, one_mul,bits,rpow_logb zero_lt_two one_lt_two.ne' (psi_pos A P hp)]

theorem at_Dp (hp : 0 < p) (hne : p ≠ 1) :
    ∃ Q, Psi A Q p = Dp A p ^ (1-1/p) := by
  obtain ⟨Q,hQ⟩ := at_cap A hp
  exact ⟨Q,by rw [psi_rpow A Q hp hne,hQ,Dp]⟩

theorem psi_extreme (hp : 0 < p) (hne : p ≠ 1) :
    ByOrder p (Psi A P p) (Dp A p ^ (1-1/p)) := by
  rw [psi_rpow A P hp hne]
  have he : (2:ℝ)^Ip A P p ≤ Dp A p := rpow_le_rpow_of_exponent_le one_le_two (Ip_le A P hp)
  exact ⟨fun h => rpow_le_rpow (rpow_nonneg zero_le_two _) he
    (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using h.le))),
    fun h => rpow_le_rpow_of_nonpos (rpow_pos_of_pos zero_lt_two _) he
    (sub_nonpos.mpr ((le_div_iff₀ hp).mpr (by simpa using h.le)))⟩

theorem Dp_of_extreme (hp : 0 < p) (hne : p ≠ 1) (hd : 0 ≤ d)
    (h : ∀ P, ByOrder p (Psi A P p) (d ^ (1-1/p)))
    (e : ∃ P, Psi A P p = d ^ (1-1/p)) : Dp A p = d := by
  obtain ⟨Q,hQ⟩ := e
  obtain ⟨R,hR⟩ := at_Dp A hp hne
  have h1 := h R
  rw [hR] at h1
  have h2 := psi_extreme A Q hp hne
  rw [hQ] at h2
  have hs : 1-1/p ≠ 0 := sub_ne_zero.mpr (by
    intro h
    exact hne (by simpa using (eq_div_iff hp.ne').mp h))
  have hh := congrArg (fun x : ℝ => x ^ (1-1/p)⁻¹) (h1.antisymm h2 hne)
  simpa only [rpow_rpow_inv (Dp_pos A p).le hs,rpow_rpow_inv hd hs] using hh

theorem at_one_of_away (f g : ℝ → ℝ) (hf : ContinuousAt f 1) (hg : ContinuousAt g 1)
    (h : ∀ q, 1 < q → f q = g q) : f 1 = g 1 :=
  tendsto_nhds_unique_of_eventuallyEq
    (hf.continuousWithinAt (s:=Set.Ioi 1)) (hg.continuousWithinAt (s:=Set.Ioi 1))
    (eventually_mem_nhdsWithin.mono fun x hx => h x hx)

theorem continuousAt_Dp : ContinuousAt (Dp A) 1 :=
  tendsto_const_nhds.rpow (tend_Cp A tendsto_id zero_lt_one) (Or.inl (by norm_num))

variable {X : Type} [Fintype X]

theorem jensen_roots (hp : 0 < p) (w z : X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hz : ∀ i, 0 ≤ z i) :
    ByOrder p (∑ i, w i * z i ^ (1/p)) ((∑ i, w i * z i) ^ (1/p)) := by
  constructor
  · intro h
    have he := (convexOn_rpow h.le).map_sum_le (p:=fun i => (z i)^(1/p))
      (fun i _ => hw i) hw1 (fun i _ => rpow_nonneg (hz i) _)
    simp only [smul_eq_mul,one_div,rpow_inv_rpow (hz _) hp.ne'] at he
    have hn : 0 ≤ ∑ i, w i * z i ^ (1/p) :=
      sum_nonneg fun i _ => mul_nonneg (hw i) (rpow_nonneg (hz i) _)
    rw [one_div] at hn ⊢
    exact (rpow_rpow_inv hn hp.ne').symm.le.trans
      (rpow_le_rpow (rpow_nonneg hn p) he (inv_nonneg.mpr hp.le))
  · intro h
    exact (convexOn_rpow ((le_div_iff₀ hp).mpr (by simpa using h.le))).map_sum_le
      (p:=z) (fun i _ => hw i) hw1 (fun i _ => hz i)

theorem mix_entry (hx : 0 ≤ a) (hd : 0 < d) :
    d * (a/d)^(1/p) = a^(1/p)*d^(1-1/p) := by
  rw [Real.div_rpow hx hd.le,rpow_sub hd,rpow_one]
  ring

theorem mix_opt (hp : 0 < p) (D x : X → ℝ) (hd : ∀ i, 0 < D i)
    (hx : ∀ i, 0 ≤ x i) (hx1 : ∑ i, x i = 1) (hs : 0 < ∑ i, D i) :
    ByOrder p (∑ i, (x i)^(1/p)*(D i)^(1-1/p)) ((∑ i, D i) ^ (1-1/p)) := by
  let s := ∑ i, D i
  let w i := D i / s
  let z i := x i / D i
  have ht := jensen_roots hp w z (fun i => div_nonneg (hd i).le hs.le)
    (by simp [w,s,← sum_div,div_self hs.ne']) (fun i => div_nonneg (hx i) (hd i).le)
  have he : ∑ i, w i * z i = 1/s := by
    rw [← hx1,sum_div]
    apply sum_congr rfl
    intro i _
    dsimp [w,z]
    field_simp [(hd i).ne'] <;> ring
  rw [he] at ht
  have he' := ht.mul hs.le
  rw [mul_sum,mix_entry zero_le_one hs,one_rpow,one_mul] at he'
  have hf (i : X) : (∑ i, D i) * (w i * (z i)^(1/p)) = x i ^ (1/p) * D i ^ (1-1/p) := by
    dsimp [w,z]
    rw [← mul_assoc,mul_div_cancel₀ _ hs.ne',mix_entry (hx i) (hd i)]
  simpa only [hf] using he'

theorem mix_at (ha : 0 < a) (hd : 0 < d) :
    (a/d)^(1/p) * a^(1-1/p) = a / d^(1/p) := by
  rw [Real.div_rpow ha.le hd.le,div_mul_eq_mul_div,← rpow_add ha,add_sub_cancel,
    rpow_one]
end Info.Scale
