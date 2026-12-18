import Information.RankTrial

/-! The absolute bias of mean saving costs a single defect bound.
    Conditioning is allowed on any event of positive probability. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {Ω X Y Z : Type} [Fintype Ω] {N d : ℕ}
variable {p : Law Ω} {x : Ω → X} {w : Ω → Y} {v : Ω → Z}

lemma density_mean (p : Law Ω) (x : Ω → X) (w : Ω → Y) (v : Ω → Z) :
    p.mean (density p x w x v) = H p x w - H p x v := by
  rw [H,H,← Law.mean_sub]
  apply congrArg p.mean
  funext u
  rw [density,logb_div (prob_pos _ _ _ _).ne' (prob_pos _ _ _ _).ne']
  ring

lemma H_self (p : Law Ω) (x : Ω → X) (w : Ω → Y) :
    H p x (fun u => (w u,x u)) = 0 := by
  have he (u : Ω) : prob p x (fun u => (w u,x u)) u = 1 := by
    rw [prob_eq]
    apply (div_eq_one_iff_eq (atom_pos _ _ _).ne').mpr
    refine sum_congr rfl fun _ _ => ?_
    simp only [Prod.mk.injEq]
    split_ifs <;> tauto
  simp [H,he,Law.mean_const]

theorem mean_saving_bound (hn : 0 < N) (s : Orders p x w N) (t : Orders p x v N)
    (hs : SupportLe x w d) (ht : SupportLe x v d) :
    |(p.pair (aux hn)).mean (saving s t) - (H p x w - H p x v)| ≤ logb 2 (h (d*N) / h N) := by
  have hm : (p.pair (aux hn)).mean (err s t) =
      (p.pair (aux hn)).mean (D t) - (p.pair (aux hn)).mean (D s) := by
    rw [← Law.mean_sub]
    exact congrArg _ (funext (err_eq s t))
  have hh : (p.pair (aux hn)).mean (fun u => density p x w x v u.1) = H p x w - H p x v := by
    rw [Law.pair_mean]
    simp only [Law.mean_const,density_mean]
  rw [← hh,← Law.mean_sub]
  change |(p.pair (aux hn)).mean (err s t)| ≤ _
  rw [hm]
  have h₁ := meanD_bound hn s hs
  have h₂ := meanD_bound hn t ht
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem mean_saving_limit (s : ∀ n, Orders p x w (n+1)) (t : ∀ n, Orders p x v (n+1)) :
    Tendsto (fun n => (p.pair (aux (Nat.succ_pos n))).mean (saving (s n) (t n))) atTop
      (𝓝 (H p x w - H p x v)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (log_ratio_lim (pos_card p x))
  rw [Real.dist_eq]
  exact mean_saving_bound _ _ _ (row_size _ _) (row_size _ _)

def eventProb (p : Law Ω) (E : Set Ω) := p.mean (fun u => if u ∈ E then 1 else 0)

theorem conditional_saving (s : ∀ n, Orders p x w (n+1)) (t : ∀ n, Orders p x v (n+1))
    (E : Set Ω) (he : 0 < eventProb p E) :
    Tendsto (fun n => (p.pair (aux (Nat.succ_pos n))).mean
      (fun a => if a.1 ∈ E then |err (s n) (t n) a| else 0) / eventProb p E)
      atTop (𝓝 0) := by
  have h := (paired_Lr s t (r:=1) le_rfl).div_const (eventProb p E)
  simp only [rpow_one,zero_div] at h
  refine squeeze_zero (fun n => div_nonneg (Law.mean_nonneg _
    (fun a => by split; exact abs_nonneg _;exact le_rfl)) he.le) (fun n => ?_) h
  exact div_le_div_of_nonneg_right (Law.mean_mono _ fun _ => by
    split;exact le_rfl;exact abs_nonneg _) he.le

lemma channel_projection [Fintype X] (p : Info.Law X) [Fintype Y] [Fintype Z]
    (K : Channel X Y) (J : Channel X Z) (f : Z → Y) (hf : projects K J f) :
    conditionalI p K J f =
      H (jointLaw p J) (state p J) (f ∘ lastObs p J) -
      H (jointLaw p J) (state p J) (lastObs p J) := by
  rw [← density_mean]
  rw [funext (path_density p K J f hf)]
  exact (path_expect p J (fun i z => logb 2 (condRatio p K J f i z))).symm

end Info.Rank
