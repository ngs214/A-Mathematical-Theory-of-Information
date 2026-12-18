import Information.RankProducts

/-! Removing null columns and merging proportional columns via the law
    of the posterior under one fixed full-support prior. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter Info.Tables Info.Bayes
open scoped Classical Topology
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]

def reducedExp (A : Exp X) :=
  (∀ y, ∃ i, 0 < (A.W i).p y) ∧ (∀ y z, direction A.W y z → y = z)

variable (p : Law X) (K : Channel X Y)

omit [Nonempty X] in
lemma content_pos (v : ↥(suppPost p K)) : 0 < posteriorLaw p K v := by
  have hv := mem_filter.mp v.2
  obtain ⟨y,_,hy⟩ := mem_image.mp hv.1
  have h : 0 < mass p.mass K y := by
    refine lt_of_le_of_ne (mass_nn (source_nn p) K y) ?_
    intro h
    have hs := hv.2.2
    simp [← hy,posterior,← h] at hs
  refine sum_pos' (fun z _ => ?_) ⟨y,mem_univ _,?_⟩
  · split
    · exact mass_nn (source_nn p) _ _
    · exact le_rfl
  · simpa only [hy,if_true] using h

omit [Nonempty X] in
def compactChannel : Channel X ↥(suppPost p K) := fun i =>
  ⟨fun v => posteriorLaw p K v * biasRoot p v i, fun v =>
    mul_nonneg (content_pos p K v).le
      (div_nonneg ((mem_filter.mp v.2).2.1 _) (source_nn p i)), by
    apply Eq.trans (Finset.sum_attach (suppPost p K) (fun v => posteriorLaw p K v * biasRoot p v i))
    rw [← value_on p K _ (Finset.Subset.refl _) (fun v => biasRoot p v i)]
    exact (sum_congr rfl (fun y _ => (post_scale p K y i).symm)).trans (K i).total⟩

omit [Nonempty X] in
lemma compact_mass (v : ↥(suppPost p K)) :
    mass p.mass (compactChannel p K) v = posteriorLaw p K v := by
  calc
    _ = ∑ i, posteriorLaw p K v * v.val i := by
      refine sum_congr rfl fun i _ => ?_
      simp only [compactChannel,biasRoot,mul_left_comm (p.mass i),mul_div_cancel₀ _ (p.pos i).ne']
    _ = _ := by rw [← mul_sum, (mem_filter.mp v.2).2.2, mul_one]

omit [Nonempty X] in
lemma compact_post (v : ↥(suppPost p K)) :
    posterior p.mass (compactChannel p K) v = v.val := by
  funext i
  rw [posterior,compact_mass]
  simp only [compactChannel,biasRoot,mul_left_comm (p.mass i),mul_div_cancel₀ _ (p.pos i).ne',
    mul_div_cancel_left₀ _ (content_pos p K v).ne']

omit [Nonempty X] in
lemma compact_iso : Equivalent Set.univ (compactChannel p K) K := by
  apply (experiment_recovery p _ _).mpr
  funext u
  rw [value_indicator,value_indicator,value_on p K _ (Finset.Subset.refl _)]
  simp only [Rank.value,compact_mass,compact_post]
  exact sum_attach (suppPost p K) (fun w => posteriorLaw p K w * (if w = u then 1 else 0))

def merged (A : Exp X) : Exp X :=
  let K := compactChannel (full X) A.W
  letI : Nonempty ↥(suppPost (full X) A.W) :=
    ⟨(law_live (K (Classical.arbitrary X))).choose⟩
  ⟨_,K⟩

theorem merged_iso (A : Exp X) : iso (merged A) A := compact_iso _ _

theorem merged_reduced (A : Exp X) : reducedExp (merged A) := by
  let K := compactChannel (full X) A.W
  have hp (v : (merged A).Y) : 0 < mass (full X).mass K v := by
    rw [show K = compactChannel (full X) A.W by rfl,compact_mass]
    exact content_pos _ _ _
  constructor
  · intro y
    by_contra! hn
    exact (hp y).not_le (sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (source_nn _ _) (hn i))
  · intro y z h
    have he := (direction_iff (full X) K y z (hp y) (hp z)).mp h
    exact Subtype.ext ((compact_post _ _ y).symm.trans (he.trans (compact_post _ _ z)))

end Info.Rank
