import Information.RankPrivate

/-! Uniform splitting into a prescribed common alphabet size. The
    conditional row values and all level multiplicities are explicit. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X Y : Type} [Fintype Y]

def copies (K : Channel X Y) (M : ℕ) (hM : 0 < M) (hd : Fintype.card Y ∣ M) :
    Channel X (Fin M) :=
  let k := M / Fintype.card Y
  have hk : Fintype.card Y * k = M := Nat.mul_div_cancel' hd
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Y × Fin k) = M by
    rw [Fintype.card_prod,Fintype.card_fin,hk])
  haveI : NeZero k := ⟨fun h => by rw [h,mul_zero] at hk;omega⟩
  fun i => ⟨fun w => (K i).p (e.symm w).1 / k, fun w => div_nonneg ((K i).nonneg _) (by positivity),
    by
      rw [← Equiv.sum_comp e (fun w => (K i).p (e.symm w).1 / k)]
      simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,mul_div_cancel₀ _ (show (k:ℝ) ≠ 0 by exact_mod_cast NeZero.ne k),Info.Law.total]⟩

lemma count_ind {W : Type} [Fintype W] (f : W → Prop) [DecidablePred f] :
    (univ.filter f).card = ∑ w, if f w then (1:ℕ) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem uniform_split (K : Channel X Y) (M : ℕ) (hM : 0 < M) (hd : Fintype.card Y ∣ M) :
    Equivalent Set.univ K (copies K M hM hd) ∧
    ∀ i (a : ℝ),
      ((univ.filter (fun w => (copies K M hM hd i).p w = a / M)).card =
        (univ.filter (fun y => (K i).p y = a / Fintype.card Y)).card * (M / Fintype.card Y)) := by
  let k := M / Fintype.card Y
  have hk : Fintype.card Y * k = M := Nat.mul_div_cancel' hd
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Y × Fin k) = M by
    rw [Fintype.card_prod,Fintype.card_fin,hk])
  haveI : NeZero k := ⟨fun h => by rw [h,mul_zero] at hk;omega⟩
  have hkp : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have he (i : X) (w : Y × Fin k) : (copies K M hM hd i).p (e w) = (K i).p w.1 / k := by
    change (K i).p (e.symm (e w)).1 / k = _
    rw [e.symm_apply_apply]
  constructor
  · let D : Channel Y (Fin k) := fun _ =>
      ⟨fun _ => 1/k,fun _ => by positivity,by simp [hkp]⟩
    let T : Channel X (Y × Fin k) := fun i => linked (K i) D
    apply Equivalent.trans (Equivalent.symm (linked_left D T (K:=K) (L:=Set.univ)
      (fun _ _ _ _ => rfl)))
    apply col_iso T _ e
    intro i w
    rw [he]
    simp [T,D,linked,div_eq_mul_inv]
  · intro i a
    have heq (w : Y × Fin k) : (copies K M hM hd i).p (e w) = a / M ↔
        (K i).p w.1 = a / Fintype.card Y := by
      rw [he,show (M:ℝ) = Fintype.card Y * (k:ℝ) by exact_mod_cast hk.symm,
        ← div_div,div_left_inj' hkp]
    change _ = _ * k
    rw [count_ind,count_ind]
    rw [← Equiv.sum_comp e (fun w => if (copies K M hM hd i).p w = a / M then (1:ℕ) else 0),
      Fintype.sum_prod_type]
    simp only [heq,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← sum_mul,mul_comm k]

lemma split_counts (K : Channel X Y) (M d : ℕ) (hM : 0 < M) (hd : Fintype.card Y ∣ M)
    (hc : 2*d ∣ Fintype.card Y) (r z : ℝ)
    (h : ∀ i (j : Fin (2*d)),
      (univ.filter (fun y => (K i).p y = r^j.val / (Fintype.card Y * z))).card =
      Fintype.card Y / (2*d)) :
    Equivalent Set.univ K (copies K M hM hd) ∧
      ∀ i (j : Fin (2*d)),
      (univ.filter (fun w => (copies K M hM hd i).p w = r^j.val / (M * z))).card =
      M / (2*d) := by
  refine ⟨(uniform_split K M hM hd).1,fun i j => ?_⟩
  have hh := (uniform_split K M hM hd).2 i (r^j.val / z)
  simp only [div_div,mul_comm z] at hh
  rw [hh,h]
  rw [mul_comm,← Nat.mul_div_assoc _ hc,Nat.div_mul_cancel hd]

lemma uniform_levels (K : Channel X Y) (M d : ℕ) (hM : 0 < M) (hd : Fintype.card Y ∣ M)
    (hc : 2*d ∣ Fintype.card Y) (r z : ℝ) (hr : 1 < r) (hz : 0 < z)
    (s : X → Y → Fin (2*d))
    (hs : ∀ i (j : Fin (2*d)), (univ.filter (fun y => s i y = j)).card = Fintype.card Y / (2*d))
    (h : ∀ i y, (K i).p y = r^(s i y).val / (Fintype.card Y * z)) :
    Equivalent Set.univ K (copies K M hM hd) ∧
      ∀ i (j : Fin (2*d)),
      (univ.filter (fun w => (copies K M hM hd i).p w = r^j.val / (M * z))).card =
      M / (2*d) := by
  apply split_counts K M d hM hd hc r z
  intro i j
  have hY : 0 < Fintype.card Y := Nat.pos_of_dvd_of_pos hd hM
  rw [← hs i j]
  congr 1
  ext y
  simp only [mem_filter,h,div_left_inj' (show (Fintype.card Y : ℝ)*z ≠ 0 by positivity),
    (pow_right_strictMono₀ hr).injective.eq_iff,Fin.val_inj]

lemma common_multiple {Z : Type} [Fintype Z] (W : Z → Type) [∀ z, Fintype (W z)]
    [∀ z, Nonempty (W z)] : ∃ M : ℕ, 0 < M ∧ ∀ z, Fintype.card (W z) ∣ M :=
  ⟨∏ z, Fintype.card (W z),prod_pos fun _ _ => Fintype.card_pos,fun z =>
    dvd_prod_of_mem _ (mem_univ z)⟩

end Info.Rank
