import Information.RankFourLaw

/-! Adding an independent fair bit duplicates every probability and
    consecutive ranks are optimal. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I : Type} [Fintype I]

def fair : Law (Fin 2) := ⟨fun _ => 1/2,fun _ => by norm_num,by norm_num⟩
def coinOrdering (a : Law I) (s : Sorted a.mass) : Sorted (a.pair fair).mass where
  ord := ((Equiv.prodCongr s.ord (Equiv.refl (Fin 2))).trans finProdFinEquiv).trans
    (finCongr (by rw [Fintype.card_prod,Fintype.card_fin]))
  sorted := by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    simp [Fin.le_def,finProdFinEquiv_apply_val] at he
    have h : s.ord i ≤ s.ord j := by omega
    exact mul_le_mul_of_nonneg_right (s.sorted h) (fair.pos _).le

lemma coin_rank (a : Law I) (s : Sorted a.mass) (i : I) (b : Fin 2) :
    (coinOrdering a s).rank (i,b) = 2 * (s.rank i - 1) + idx b := by
  simp [Sorted.rank,coinOrdering,idx,finProdFinEquiv_apply_val]
  ring

def avgRank (a : Law I) := a.mean (G a)

theorem fair_doubling (a : Law I) : avgRank (a.pair fair) = 2 * avgRank a - 1/2 := by
  have he := rank_eq (a.pair fair) (coinOrdering a (sort _)) id (fun _ _ _ h => h)
  simp only [id_eq] at he
  rw [avgRank,← he,Law.pair_mean]
  have h (i : I) : fair.mean (fun b => (coinOrdering a (sort a.mass)).rank (i,b)) =
      2 * G a i - 1/2 := by
    simp only [Law.mean,Fin.sum_univ_two,coin_rank,G,fair]
    norm_num [idx]
    ring
  simp only [h,Law.mean_sub,Law.mean_smul,Law.mean_const,avgRank]

lemma fair_ratio (a : Law I) :
    avgRank (a.pair fair) / avgRank a = 2 - 1 / (2 * avgRank a) := by
  have hp : 0 < avgRank a := a.mean_pos ((sort a.mass).pos)
  rw [fair_doubling]
  field_simp
  ring

lemma fair_known [Subsingleton I] (a : Law I) :
    avgRank (a.pair fair) / avgRank a = 3/2 := by
  have hn : Fintype.card I = 1 := Fintype.card_eq_one_iff.mpr
    ⟨a.nonempty.some,fun _ => Subsingleton.elim _ _⟩
  have hg : G a = fun _ => 1 := by
    funext i
    have h := ((sort a.mass).ord i).isLt
    have he : ((sort a.mass).ord i).val = 0 := by omega
    simp [G,Sorted.rank,idx,he]
  rw [fair_ratio,avgRank,hg,Law.mean_const]
  norm_num

lemma uniform_avg (n : ℕ) : avgRank (full (Fin (n+1))) = ((n:ℝ)+2)/2 := by
  let a := full (Fin (n+1))
  have hs : ∑ i, G a i = ∑ j : Fin (Fintype.card (Fin (n+1))), idx j :=
    (sort a.mass).ord.sum_comp idx
  have hh (k : ℕ) : ∑ j : Fin k, idx j = (k:ℝ) * (k+1) / 2 := by
    rw [show (∑ j : Fin k, idx j) = ∑ i ∈ range k, ((i:ℝ)+1) from
      Fin.sum_univ_eq_sum_range (fun i : ℕ => (i:ℝ)+1) k]
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih];push_cast;ring
  have he (i : Fin (n+1)) : a i = 1/((n:ℝ)+1) := by simp [a,full,normalize]
  change a.mean (G a) = _
  rw [Law.mean]
  simp_rw [he]
  rw [← mul_sum,hs,hh,Fintype.card_fin]
  push_cast
  field_simp
  ring

theorem fair_limit :
    Tendsto (fun n : ℕ => avgRank ((full (Fin (n+1))).pair fair) / avgRank (full (Fin (n+1))))
      atTop (𝓝 2) := by
  simp_rw [fair_ratio,uniform_avg]
  simp only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hl : Tendsto (fun n : ℕ => (n:ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x:=(2:ℝ))).sub
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hl)

end Info.Rank
