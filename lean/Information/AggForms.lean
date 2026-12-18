import Information.AggCal
noncomputable section
open Finset Real

open scoped Classical
namespace Info.Obs
open Bayes

variable {X : Type} [Fintype X] {F : Exp X → ℝ}
variable {R T : Form X} {s : ℝ} {a : Col X}

def Valid (R : Form X) : Prop := ∃ (c : ℝ) (_ : 0 < c) (P : Exp X), R = c • sig P

def H (F : Exp X → ℝ) (R : Form X) :=
  sSup {v : ℝ | ∃ (c : ℝ) (_ : 0 < c) (P : Exp X), R = c • sig P ∧ v = c * F P}

omit [Fintype X] in
theorem valid_sig (P : Exp X) : Valid (sig P) := ⟨1,one_pos,P,(one_smul _ _).symm⟩

theorem valid_ray (ha : NN a) : Valid (ray a) := by
  let c := 1 + ∑ i, a i
  have hc : 0 < c := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => ha i)
  have hu : ∀ i, a i/c ≤ 1 := fun i => (div_le_one hc).mpr
    ((single_le_sum (f := a) (fun i _ => ha i) (mem_univ i)).trans (le_add_of_nonneg_left one_pos.le))
  refine ⟨c,hc,fill _ (fun i => div_nonneg (ha i) hc.le) hu,?_⟩
  rw [sig_fill,← ray_scale hc.le]
  exact congrArg ray (funext fun i => (mul_div_cancel₀ _ hc.ne').symm)

theorem valid_unit : Valid (ray (1 : Col X)) := valid_ray fun _ => zero_le_one

theorem valid_zero : Valid (0 : Form X) :=
  ⟨1,one_pos,U 0,by rw [sig_U (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩),zero_smul,one_smul]⟩

omit [Fintype X] in
theorem Valid.add (u : Valid R) (v : Valid T) : Valid (R+T) := by
  obtain ⟨c,hc,P,rfl⟩ := u
  obtain ⟨d,hd,Q,rfl⟩ := v
  have he := add_pos hc hd
  let p : c/(c+d) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hc.le he.le,(div_le_one he).mpr (le_add_of_nonneg_right hd.le)⟩
  refine ⟨_,he,mix _ p P Q,?_⟩
  rw [sig_mix,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ he.ne',mul_sub,mul_one,
    mul_div_cancel₀ _ he.ne',add_sub_cancel_left]

theorem Valid.smul (u : Valid R) (hs : 0 ≤ s) : Valid (s • R) := by
  rcases hs.eq_or_lt with e|e
  · rw [← e,zero_smul]; exact valid_zero
  obtain ⟨c,hc,P,rfl⟩ := u
  exact ⟨_,mul_pos e hc,P,smul_smul _ _ _⟩

variable [Nonempty X]

theorem Score.unique (h : Score F) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {P Q : Exp X}
    (e : c • sig P = d • sig Q) : c * F P = d * F Q := by
  have aux : ∀ {c d : ℝ}, 0 < c → 0 < d → c ≤ d → ∀ P Q, c • sig P = d • sig Q →
      c * F P = d * F Q := by
    intro a b ha hb he A B he'
    have hs : a/b ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg ha.le hb.le,(div_le_one hb).mpr he⟩
    have k : sig (Bayes.prod (U (a/b)) A) = sig B := by
      rw [sig_erasure _ hs,div_eq_inv_mul,← smul_smul,he',inv_smul_smul₀ hb.ne']
    rw [← h.resp k,h.product,h.erase hs,← mul_assoc,mul_div_cancel₀ _ hb.ne']
  exact (le_total c d).elim (fun he => aux hc hd he _ _ e)
    (fun he => (aux hd hc he _ _ e.symm).symm)

theorem Score.H_eq (h : Score F) {c : ℝ} (hc : 0 < c) (P : Exp X) :
    H F (c • sig P) = c * F P := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨c,hc,P,rfl,rfl⟩,?_⟩
  rintro v ⟨d,hd,Q,e,rfl⟩
  exact (h.unique hc hd e).ge

theorem Score.H_sig (h : Score F) (P : Exp X) : H F (sig P) = F P := by
  simpa using h.H_eq one_pos P

theorem Score.H_unit (h : Score F) : H F (ray 1) = 1 := by
  have he : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  simpa [sig_U he,h.erase he] using h.H_sig (U 1)

theorem Score.H_zero (h : Score F) : H F 0 = 0 := by
  have he : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  simpa [sig_U he,h.erase he] using h.H_sig (U 0)

theorem Score.H_smul (h : Score F) (u : Valid R) (hs : 0 ≤ s) :
    H F (s • R) = s * H F R := by
  rcases hs.eq_or_lt with e|e
  · rw [← e,zero_smul,zero_mul,h.H_zero]
  obtain ⟨c,hc,P,rfl⟩ := u
  rw [smul_smul,h.H_eq (mul_pos e hc),h.H_eq hc,mul_assoc]

theorem Score.H_nn (h : Score F) (u : Valid R) : 0 ≤ H F R := by
  obtain ⟨c,hc,P,rfl⟩ := u
  rw [h.H_eq hc]
  exact mul_nonneg hc.le (h.bound _).1

end Info.Obs
