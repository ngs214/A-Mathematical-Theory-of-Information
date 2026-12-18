import Information.ScaleGreedy

/-! Finite rejection simulation without measure spaces. Each proposal
and the entire row-dependent acceptance table are shared. -/
noncomputable section
open Finset
open scoped Classical
namespace Info.Scale
variable {A : Chan} {n : ℕ+}

def prepend (y : A.Y) (C : Channel A.X A.Y) (f : A.X → Bool) : Channel A.X A.Y :=
  fun x => if f x then Law.pure y else C x

theorem prepend_sim (y : A.Y) {C : Channel A.X A.Y} (h : Sim (J n).W C) (f : A.X → Bool) :
    Sim (J (n+1)).W (prepend (A:=A) y C f) := by
  change Sim (idChan (Fin n)) _ at h
  obtain ⟨R,fr,p,e,d,he⟩ := h
  change Sim (idChan (Fin (n.val+1))) _
  refine ⟨R,fr,p,(fun r x => if f x then 0 else (e r x).succ),
    (fun r => Fin.cons y (d r)),fun x z => ?_⟩
  by_cases hx : f x = true
  · simp only [prepend, hx, if_true, map_id, Fin.cons_zero, ← sum_mul,p.total,one_mul,Law.pure]
  · simp only [prepend,if_neg hx, he,map_id,Fin.cons_succ]

def coin (s : ℝ) (h : s ∈ Set.Icc (0:ℝ) 1) : Law Bool where
  p b := if b then s else 1-s
  nonneg b := by split; exact h.1; exact sub_nonneg.mpr h.2
  total := by simp

theorem offer (y : A.Y) {C : Channel A.X A.Y} (h : Sim (J n).W C)
    (s : A.X → ℝ) (hs : ∀ x, s x ∈ Set.Icc (0:ℝ) 1) :
    ∃ B : Channel A.X A.Y, Sim (J (n+1)).W B ∧
      ∀ x z, (B x).p z = (if y = z then s x else 0) + (1-s x)*(C x).p z := by
  let P (x : A.X) := coin (s x) (hs x)
  let B := combine (table P) (prepend (A:=A) y C)
  refine ⟨B,sim_average _ (prepend_sim (A:=A) y h),fun x z => ?_⟩
  let g (b : Bool) := if b then (Law.pure y).p z else (C x).p z
  have he := table_eval P x g
  change (∑ f, (table P).p f * (if f x then Law.pure y else C x).p z) = _
  simp only [apply_ite (fun p : Law A.Y => p.p z)]
  change (∑ f, (table P).p f * g (f x)) = _
  rw [← he]
  simp [P,g,coin,Law.pure,mul_ite,add_comm]

theorem reject_step (q : Law A.Y) (v : A.X → A.Y → ℝ)
    (hv : ∀ x y, v x y ∈ Set.Icc 0 (q.p y))
    {C : Channel A.X A.Y} (h : Sim (J n).W C) :
    ∃ B : Channel A.X A.Y, Sim (J (n+1)).W B ∧
      ∀ x z, (B x).p z = v x z + (1 - ∑ y, v x y) * (C x).p z := by
  have hu (y : A.Y) (x : A.X) : v x y / q.p y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (hv x y).1 (q.nonneg _), div_le_one_of_le₀ (hv x y).2 (q.nonneg _)⟩
  choose D hD hd using fun y => offer (A:=A) y h (fun x => v x y / q.p y) (hu y)
  have he (x : A.X) (y : A.Y) : q.p y * (v x y / q.p y) = v x y := by
    rcases (q.nonneg y).eq_or_lt with hq|hq
    · rw [← hq,zero_mul]
      exact (hv x y).1.antisymm ((hv x y).2.trans_eq hq.symm)
    · exact mul_div_cancel₀ _ hq.ne'
  refine ⟨combine q D,sim_average q hD,fun x z => ?_⟩
  simp only [combine,hd,mul_add,mul_ite,mul_zero,he,← mul_assoc,mul_sub,mul_one,
    sum_add_distrib,← sum_mul,sum_sub_distrib,q.total]
  simp

theorem reject (q : Law A.Y) (v : A.X → A.Y → ℝ)
    (hv : ∀ x y, v x y ∈ Set.Icc 0 (q.p y)) (n : ℕ+) :
    ∃ C : Channel A.X A.Y, Sim (J n).W C ∧
      ∀ x z, geom (1 - ∑ y, v x y) n.val * v x z ≤ (C x).p z := by
  induction n using PNat.recOn with
  | one =>
    refine ⟨fun _ => q,?_,fun x z => ?_⟩
    · change Sim (idChan (Fin (1:ℕ+))) _
      refine ⟨A.Y,inferInstance,q,fun _ _ => 0,fun y _ => y,fun _ z => ?_⟩
      simp only [map_id]
      simp [mul_ite]
    · simpa [geom,PNat.val_ofNat] using (hv x z).2
  | succ n ih =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨B,hB,hb⟩ := reject_step (A:=A) q v hv hC
    refine ⟨B,hB,fun x z => ?_⟩
    have hp : 0 ≤ 1 - ∑ y, v x y := sub_nonneg.mpr
      ((sum_le_sum (s:=univ) fun y _ => (hv x y).2).trans_eq q.total)
    change geom _ (n.val+1) * _ ≤ _
    rw [geom_succ,add_mul,one_mul,mul_assoc,hb]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc x z) hp)

theorem blind_constant (C : Channel A.X A.Y) (h : Sim (J 1).W C) :
    ∃ q : Law A.Y, ∀ x y, (C x).p y = q.p y := by
  obtain ⟨R,fr,p,e,d,he⟩ := h
  let x := Classical.choice A.nx
  refine ⟨C x,fun z y => ?_⟩
  rw [he,he]
  apply sum_congr rfl
  intro i _
  have hh : e i z = e i x := by
    change R → A.X → Fin 1 at e
    exact Subsingleton.elim (α:=Fin 1) (e i z) (e i x)
  rw [hh]

theorem geom_nonneg {t : ℝ} (h : 0 ≤ t) (n : ℕ) : 0 ≤ geom t n :=
  sum_nonneg fun _ _ => pow_nonneg h _

theorem geom_pos {t : ℝ} (h : 0 ≤ t) (n : ℕ+) : 0 < geom t n.val :=
  sum_pos' (fun _ _ => pow_nonneg h _) ⟨0,mem_range.mpr n.pos,by simp⟩

theorem geom_mono {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (n : ℕ) :
    geom s n ≤ geom t n :=
  sum_le_sum fun _ _ => pow_le_pow_left₀ hs ht _

theorem reject_price (A : Chan) (n : ℕ+) {a : ℝ} (ha : 0 ≤ a)
    (he : simErr A n = a^n.val) : simErr A n ≤ loss (geom a n.val) (J 1).W A.W := by
  let s := geom a n.val
  have hs : 0 < s := geom_pos ha n
  by_contra! hn
  obtain ⟨C,hC,hv⟩ := (loss_game s (J 1).W A.W).1
  obtain ⟨q,hq⟩ := blind_constant (A:=A) C hC
  let v (x : A.X) (y : A.Y) := min ((A.W x).p y) (s*q.p y) / s
  have hvb (x : A.X) (y : A.Y) : v x y ∈ Set.Icc 0 (q.p y) := by
    refine ⟨div_nonneg (le_min (Law.nonneg _ _) (mul_nonneg hs.le (q.nonneg _))) hs.le,?_⟩
    rw [show v x y = _ / s from rfl, div_le_iff₀ hs,mul_comm]
    exact min_le_right _ _
  let t (x : A.X) := 1 - ∑ y, v x y
  have ht (x : A.X) : 0 ≤ t x := sub_nonneg.mpr
    ((sum_le_sum (s:=univ) fun y _ => (hvb x y).2).trans_eq q.total)
  have ht' (x : A.X) : t x < a := by
    obtain ⟨E,hE⟩ := (short_max s (A.W x) (C x)).1
    have hx : 1 - common s (A.W x) (C x) < a^n.val :=
      hE.ge.trans_lt (((le_peak (test s A.W C) (x,E)).trans_eq hv).trans_lt (hn.trans_eq he))
    have hc : common s (A.W x) (C x) = s * ∑ y, v x y := by
      simp only [common,hq,v,mul_sum,mul_div_cancel₀ _ hs.ne']
    have hh : s * (1-a) = 1 - a^n.val := geom_mul _ _
    rw [hc] at hx
    apply lt_of_mul_lt_mul_left _ hs.le
    unfold t
    linarith
  obtain ⟨B,hB,hb⟩ := reject (A:=A) q v hvb n
  obtain ⟨⟨x,E⟩,hmax⟩ := at_peak (test 1 A.W B)
  have heq := ((loss_game 1 (J n).W A.W).2.1 B hB).trans_eq hmax
  have hu : test 1 A.W B (x,E) ≤ 1 - common 1 (A.W x) (B x) :=
    (short_max _ _ _).2 (Set.mem_range_self E)
  have hl : 1 - (t x)^n.val ≤ common 1 (A.W x) (B x) := by
    rw [← geom_mul]
    have htx : 1 - t x = ∑ y, v x y := sub_sub_cancel _ _
    rw [htx,mul_sum]
    apply sum_le_sum
    intro y _
    rw [one_mul]
    refine le_min ?_ (hb x y)
    apply (mul_le_mul_of_nonneg_right (geom_mono (ht x) (ht' x).le n.val) (hvb x y).1).trans
    change s * (min _ _ / s) ≤ _
    rw [mul_div_cancel₀ _ hs.ne']
    exact min_le_left _ _
  have hlt := pow_lt_pow_left₀ (ht' x) (ht x) n.pos.ne'
  exact not_le_of_gt hlt (he.ge.trans ((heq.trans hu).trans (by linarith)))

end Info.Scale
