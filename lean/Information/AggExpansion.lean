import Information.AggAction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
noncomputable section
open Real Set Filter Topology Asymptotics
open scoped Classical
namespace Info.Obs
open Bayes

variable {X : Type} [Fintype X] {F : Exp X → ℝ}
variable {q : ℝ} {hq : q ∈ Icc (0:ℝ) 1}

def line (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (P : Exp X) (s : ℝ) :=
  dilute q hq (Bayes.prod (U s) P)

def Local (F : Exp X → ℝ) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) : Prop :=
  ∀ P Q, F P = F Q → (fun s => F (line q hq P s) - F (line q hq Q s))
    =o[𝓝[>] 0] (fun s => s)

def L (R : Form X) (s : ℝ) := ray (1 : Col X) + s • R

theorem Affine.dilutes (h : Affine F) (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
    Dilution F q hq := by
  intro P Q e
  unfold dilute
  rw [h,h,e]

theorem Dilution.local_cond (d : Dilution F q hq) (h : Score F) : Local F q hq := by
  intro P Q e
  have hh : (fun s => F (line q hq P s) - F (line q hq Q s)) = fun _ => (0:ℝ) := by
    funext s
    exact sub_eq_zero.mpr (d _ _ (by rw [h.product,h.product,e]))
  rw [hh]
  exact isLittleO_zero _ _

theorem sig_line (P : Exp X) (hq : q ∈ Icc (0:ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    sig (line q hq P s) = q • (s • sig P) + (1-q) • ray 1 := by
  rw [line,dilute,sig_mix,sig_erasure _ hs,sig_U (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩),
    one_smul]

variable [Nonempty X]

theorem Score.line_erase (h : Score F) (hq : q ∈ Icc (0:ℝ) 1) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    F (line q hq (U t) s) = q * s * t + (1-q) := by
  have e : q * s * t + (1-q) ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg (mul_nonneg hq.1 hs.1) ht.1) (sub_nonneg.mpr hq.2)
    · linarith [mul_le_of_le_one_right (mul_nonneg hq.1 hs.1) ht.2,
        mul_le_of_le_one_right hq.1 hs.2]
  rw [← h.erase e]
  apply h.resp
  rw [sig_line _ _ hs,sig_U ht,sig_U e,smul_smul,smul_smul,add_smul,mul_assoc]

theorem Local.deriv (d : Local F q hq) (h : Score F) (P : Exp X) :
    HasDerivWithinAt (fun s => F (line q hq P s)) (q * F P) (Ioi 0) 0 := by
  have ht := h.bound P
  let Q : Exp X := U (F P)
  have e : F (line q hq P 0) = F (line q hq Q 0) := by
    apply h.resp
    simp only [sig_line _ _ (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩),zero_smul]
  have he : HasDerivWithinAt (fun s => F (line q hq P s) - F (line q hq Q s))
      0 (Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_isLittleO]
    simpa only [e,sub_self,sub_zero,smul_zero] using d P Q (h.erase ht).symm
  have hu : HasDerivWithinAt (fun s => F (line q hq Q s)) (q * F P) (Ioi 0) 0 := by
    have hu' : HasDerivAt (fun s : ℝ => q * s * F P + (1-q)) (q * F P) 0 := by
      simpa using ((((hasDerivAt_id' (0:ℝ)).const_mul q).mul_const (F P)).add_const (1-q))
    apply hu'.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
        with s hs hs'
      exact h.line_erase hq ⟨le_of_lt hs,le_of_lt hs'⟩ ht
    · exact h.line_erase hq ⟨le_rfl,zero_le_one⟩ ht
  simpa only [zero_add,sub_add_cancel] using he.add hu

theorem Local.expansion (d : Local F q hq) (h : Score F) (h₀ : 0 < q) (h₁ : q < 1)
    {R : Form X} (u : Valid R) : HasDerivWithinAt (fun s => H F (L R s)) (H F R) (Ioi 0) 0 := by
  obtain ⟨c,hc,P,rfl⟩ := u
  let k : ℝ := c * (1-q) / q
  have hk : 0 < k := div_pos (mul_pos hc (sub_pos.mpr h₁)) h₀
  have hu : HasDerivAt (fun s : ℝ => s*k) k 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const k
  have he := ((d.deriv h P).comp_of_eq 0 (hu.hasDerivWithinAt (s := Ioi 0))
    (fun _ hs => mul_pos hs hk) (zero_mul k).symm).div_const (1-q)
  have hval : q * F P * k / (1-q) = H F (c • sig P) := by
    rw [h.H_eq hc]
    unfold k
    field_simp [h₀.ne',(sub_pos.mpr h₁).ne']
    ring
  have law : ∀ s : ℝ, 0 ≤ s → s*k ≤ 1 → H F (L (c • sig P) s) =
      F (line q hq P (s*k)) / (1-q) := by
    intro s hs hs'
    have hu' : sig (line q hq P (s*k)) = (1-q) • L (c • sig P) s := by
      rw [sig_line _ _ ⟨mul_nonneg hs hk.le,hs'⟩,L,smul_add,add_comm,
        smul_smul,smul_smul,smul_smul]
      have ke : q * (s*k) = (1-q) * (s*c) := by
        unfold k
        field_simp
        ring
      rw [ke,mul_assoc]
    rw [← h.H_sig,hu',L,h.H_smul (valid_unit.add (((valid_sig P).smul hc.le).smul hs))
      (sub_nonneg.mpr h₁.le),mul_div_cancel_left₀ _ (sub_pos.mpr h₁).ne']
  rw [← hval]
  apply he.congr_of_eventuallyEq
  · have lim := hu.continuousAt.tendsto
    rw [zero_mul] at lim
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lim.eventually (gt_mem_nhds one_pos))] with s hs hs'
    exact law s (le_of_lt hs) (le_of_lt hs')
  · exact law 0 le_rfl (by simp)

theorem Local.unit_increment (d : Local F q hq) (h : Score F) (h₀ : 0 < q) (h₁ : q < 1)
    {R : Form X} (u : Valid R) : H F (R + ray 1) = H F R + 1 := by
  have hu := d.expansion h h₀ h₁ (u.add valid_unit)
  have hx : HasDerivAt (fun s : ℝ => s/(1+s)) 1 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).div
      ((hasDerivAt_id' (0:ℝ)).const_add 1) (by norm_num)
  have hy := (d.expansion h h₀ h₁ u).comp_of_eq 0 (hx.hasDerivWithinAt (s := Ioi 0))
    (fun s hs => div_pos hs (add_pos one_pos hs)) (by simp)
  have hz := ((hasDerivAt_id' (0:ℝ)).const_add 1).hasDerivWithinAt.mul hy
  have he : ∀ s : ℝ, 0 ≤ s → H F (L (R + ray 1) s) =
      (1+s) * H F (L R (s/(1+s))) := by
    intro s hs
    have hp : 0 < 1+s := add_pos_of_pos_of_nonneg one_pos hs
    rw [L,L,← h.H_smul (valid_unit.add (u.smul (div_nonneg hs hp.le))) hp.le,
      smul_add,smul_add,smul_smul,mul_div_cancel₀ _ hp.ne',add_smul,one_smul]
    congr 1
    abel
  have hz' : HasDerivWithinAt (fun s => H F (L (R + ray 1) s)) (H F R + 1) (Ioi 0) 0 := by
    have hh := hz.congr (f₁ := fun s => H F (L (R + ray 1) s))
      (fun s hs => he s (le_of_lt hs)) (he 0 le_rfl)
    simpa [L,h.H_unit,add_comm] using hh
  exact (hu.derivWithin (uniqueDiffWithinAt_Ioi _)).symm.trans
    (hz'.derivWithin (uniqueDiffWithinAt_Ioi _))

end Info.Obs
