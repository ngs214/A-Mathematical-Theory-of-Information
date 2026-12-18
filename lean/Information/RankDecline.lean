import Information.RankFinite

/-! Decisions between one act and a sure reward, one-sided derivatives, and
    recovery of signed masses by a single separating projection. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables
open scoped Classical Topology
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem separate_all (S : Finset (X → ℝ)) :
    ∃ v : X → ℝ, Set.InjOn (proj v) S := by
  obtain ⟨v,hv⟩ := separate_at ((S ×ˢ S).image fun a => a.1 - a.2) 0
  refine ⟨v,fun w hw u hu he => ?_⟩
  by_contra h
  have hh := hv _ (mem_image.mpr ⟨(w,u),mem_product.mpr ⟨hw,hu⟩,rfl⟩)
    (sub_ne_zero.mpr h)
  apply hh
  simp only [proj,Pi.sub_apply,mul_sub,sum_sub_distrib,Pi.zero_apply,mul_zero,sum_const_zero]
  exact sub_eq_zero.mpr he

lemma moments_zero {I : Type} (S : Finset I) (z : I → ℝ) (γ : I → ℝ) (hi : Set.InjOn z S)
    (h : ∀ n : ℕ, n < S.card → (∑ i ∈ S, γ i * z i ^ n) = 0) :
    ∀ i ∈ S, γ i = 0 := by
  induction S using Finset.induction_on generalizing γ with
  | empty => simp
  | @insert a S ha ih =>
    have h' (n : ℕ) (hn : n ≤ S.card) :
        γ a * z a ^ n + ∑ i ∈ S, γ i * z i ^ n = 0 := by
      rw [← sum_insert (f:=fun i => γ i * z i ^ n) ha]
      exact h _ (by rw [card_insert_of_not_mem ha];omega)
    have hh : ∀ n : ℕ, n < S.card → (∑ i ∈ S, γ i * (z i - z a) * z i ^ n) = 0 := by
      intro n hn
      calc
        _ = (∑ i ∈ S, γ i * z i ^ (n+1)) - z a * ∑ i ∈ S, γ i * z i ^ n := by
          rw [mul_sum,← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by rw [pow_succ];ring
        _ = 0 := by
          have h₁ := h' (n+1) hn
          rw [pow_succ] at h₁
          linear_combination h₁ - z a * h' n hn.le
    have hz (i : I) (hi' : i ∈ S) : γ i = 0 := by
      have hx := ih (fun i => γ i * (z i - z a)) (hi.mono (by simp)) hh i hi'
      refine (mul_eq_zero.mp hx).resolve_right (sub_ne_zero.mpr fun he => ?_)
      have e : i = a := hi (mem_insert_of_mem hi') (mem_insert_self ..) he
      exact ha (e ▸ hi')
    intro i hi'
    rcases mem_insert.mp hi' with rfl|hs
    · have h₀ := h' 0 (Nat.zero_le _)
      simpa [sum_eq_zero hz] using h₀
    exact hz i hs

theorem moments_injective {I : Type} (S : Finset I) (z : I → ℝ) (γ δ : I → ℝ)
    (hi : Set.InjOn z S) (h : ∀ n : ℕ, n < S.card →
      (∑ i ∈ S, γ i * z i ^ n) = ∑ i ∈ S, δ i * z i ^ n) : Set.EqOn γ δ S := by
  intro i hS
  refine sub_eq_zero.mp (moments_zero S z (fun i => γ i - δ i) hi ?_ i hS)
  intro n hn
  simp only [sub_mul,sum_sub_distrib,h _ hn,sub_self]

lemma max_deriv_right (z t : ℝ) : HasDerivWithinAt (fun x => max z x)
    (if z ≤ t then 1 else 0) (Set.Ici t) t := by
  split
  next h =>
    refine (hasDerivAt_id' t).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (by simp)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact max_eq_right (h.trans hx)
  next h =>
    refine (hasDerivAt_const t z).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge h))] with x hx
    exact max_eq_left (le_of_lt hx)

lemma max_deriv_left (z t : ℝ) : HasDerivWithinAt (fun x => max z x)
    (if z < t then 1 else 0) (Set.Iic t) t := by
  split
  next h =>
    refine (hasDerivAt_id' t).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with x hx
    exact max_eq_right (le_of_lt hx)
  next h =>
    refine (hasDerivAt_const t z).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (by simp)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact max_eq_left (le_trans hx (le_of_not_gt h))

lemma twice_max (z t : ℝ) : 2 * max z t = z + t + |z-t| := by
  rcases le_total z t with h|h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem slope_jump {I : Type} (S : Finset I) (z γ : I → ℝ) (hi : Set.InjOn z S)
    (i : I) (h : i ∈ S) :
    ∃ l r, HasDerivWithinAt (fun t => ∑ j ∈ S, γ j * |z j-t|) l (Set.Iic (z i)) (z i) ∧
      HasDerivWithinAt (fun t => ∑ j ∈ S, γ j * |z j-t|) r (Set.Ici (z i)) (z i) ∧
      r - l = 2 * γ i := by
  have he (w t : ℝ) : |w-t| = 2 * max w t - (w+t) := by linarith [twice_max w t]
  simp only [he]
  have hc (j : I) := (hasDerivAt_id' (z i)).const_add (z j)
  refine ⟨_,_,HasDerivWithinAt.sum (fun j _ => HasDerivWithinAt.const_mul (γ j)
    (((max_deriv_left (z j) (z i)).const_mul 2).sub (hc j).hasDerivWithinAt)),
    HasDerivWithinAt.sum (fun j _ => HasDerivWithinAt.const_mul (γ j)
    (((max_deriv_right (z j) (z i)).const_mul 2).sub (hc j).hasDerivWithinAt)),?_⟩
  rw [← sum_sub_distrib,sum_eq_single_of_mem i h]
  · simp
    ring
  · intro j hj hji
    have hne : z j ≠ z i := fun e => hji (hi hj h e)
    simp only [le_iff_lt_or_eq,or_iff_left hne,sub_self]

theorem abs_injective {I : Type} (S : Finset I) (z γ δ : I → ℝ)
    (hi : Set.InjOn z S)
    (h : ∀ t : ℝ, (∑ i ∈ S, γ i * |z i - t|) = ∑ i ∈ S, δ i * |z i - t|) :
    Set.EqOn γ δ S := by
  intro i hi'
  obtain ⟨r,hr,he⟩ := small_pos (S.image (fun j => |z j - z i|))
  have eq (C : I → ℝ) : (∑ j ∈ S, C j * |z j - (z i - r)|) +
      (∑ j ∈ S, C j * |z j - (z i + r)|) -
      2*(∑ j ∈ S, C j * |z j - z i|) = 2*r*C i := by
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_eq_single_of_mem i hi']
    · simp [abs_of_pos hr]
      ring
    · intro j hj hji
      have hd : r < |z j - z i| := he _ (mem_image_of_mem _ hj)
        (abs_pos.mpr (sub_ne_zero.mpr (fun e => hji (hi hj hi' e))))
      rw [show z j - (z i - r) = z j - z i + r by ring,← sub_sub]
      have hh := hat _ r hr hd.le
      linear_combination C j * hh
  apply mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<2) hr).ne'
  rw [← eq,← eq,h,h,h]

theorem bounded_payoffs {I : Type} [Fintype I] (F : X → I → ℝ) :
    ∃ a b : ℝ, 0 < a ∧ (∀ x i, a * F x i + b ∈ Set.Ioo (0:ℝ) 1) ∧
      ∀ w : X → ℝ, ∀ i j, proj (fun x => a*F x i+b) w ≤ proj (fun x => a*F x j+b) w ↔
        proj (fun x => F x i) w ≤ proj (fun x => F x j) w := by
  obtain ⟨ε,hε,h⟩ := small_mark (by norm_num : (0:ℝ)<1/4) (fun y : X × I => F y.1 y.2) 0
  refine ⟨ε,1/2,hε,fun x i => ?_, fun w i j => ?_⟩
  · simpa only [mark,sub_zero,add_comm] using cube_mark (by norm_num : (1:ℝ)/4<1/2) h (x,i)
  · simp only [proj,add_mul,mul_assoc,sum_add_distrib,← mul_sum,add_le_add_iff_right,
      mul_le_mul_iff_of_pos_left hε]

variable (p : Law X) (K : Channel X Y)

def actValue (v : X → ℝ) (t : ℝ) := value p K (fun w => max (proj v w) t)

theorem act_deriv (v : X → ℝ) (t : ℝ) :
    HasDerivWithinAt (actValue p K v)
    (∑ y, if proj v (posterior p.mass K y) ≤ t then mass p.mass K y else 0) (Set.Ici t) t := by
  simpa only [actValue,value,mul_ite,mul_one,mul_zero] using HasDerivWithinAt.sum
    (u:=univ) (fun y _ => (max_deriv_right (proj v (posterior p.mass K y)) t).const_mul
      (mass p.mass K y))

lemma mean_proj (v : X → ℝ) : value p K (proj v) = proj v p.mass := by
  simp only [value,proj,mul_sum,mul_left_comm (mass p.mass K _),mass_post (source_nn p)]
  rw [sum_comm]
  simp [← mul_sum,Info.Law.total]

theorem decline_projection (v : X → ℝ) (t : ℝ) :
    2 * actValue p K v t = proj v p.mass + t + projValue p K v t := by
  rw [← mean_proj p K v]
  simp only [value,actValue,projValue,mul_sum,mul_left_comm (2:ℝ) (mass p.mass K _),
    twice_max,mul_add,sum_add_distrib,← sum_mul,total_mass,one_mul]

theorem act_recover (W : Channel X Z) : (∀ v t, actValue p K v t = actValue p W v t) ↔
    posteriorLaw p K = posteriorLaw p W := by
  refine ⟨fun h => projected_recovery _ _ _ ?_,fun h _ _ => value_congr p K W h _⟩
  intro v t
  linarith [decline_projection p K v t,decline_projection p W v t,h v t]

end Info.Rank
