import Information.AggSup
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Rank.Sharp
variable {I : Type} [Fintype I] {N d : ℕ} {q : Law I}

def first (hn : 0 < N) : Fin N := ⟨0,hn⟩

theorem first_rank (s : Sorted (priority q N)) (hn : 0 < N)
    (i : I) (h : defect q s (i,first hn) = 0) :
    s.rank (i,first hn) = 1 / q i := by
  have e : idx (first hn) = 1 := by simp [first,idx]
  have hp : 0 < 1 / q i / s.rank (i,first hn) := div_pos (one_div_pos.mpr (q.pos _)) (s.pos _)
  change logb 2 (idx (first hn) / q i / s.rank (i,first hn)) = 0 at h
  rw [e] at h
  have k := rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) hp
  rw [h,rpow_zero] at k
  exact ((div_eq_one_iff_eq (s.pos _).ne').mp k.symm).symm

theorem integer_ratio (s : Sorted (priority q N)) (hn : 0 < N)
    (i : I) (he : defect q s (i,first hn) = 0) (k : I) :
    ∃ n : ℕ, 0 < n ∧ q k / q i = n := by
  let x := (i,first hn)
  let count := fun r : I => ∑ j, if s.ord (r,j) ≤ s.ord x then (1:ℝ) else 0
  have ep : priority q N x = q i := by simp [x,first,idx,priority]
  have hb (r : I) : count r * q i ≤ q r := by
    refine row_count _ (q.pos _).le (q.pos _).le ?_
    intro j hj
    rw [mul_comm,← ep]
    exact (le_div_iff₀ (idx_pos j)).mp (s.sorted hj)
  have et : (∑ r, count r * q i) = ∑ r, q r := by
    rw [← sum_mul,q.total]
    have h : ∑ r, count r = s.rank x := by rw [s.count,Fintype.sum_prod_type]
    rw [h,first_rank s hn i he,div_mul_cancel₀ _ (q.pos _).ne']
  have eq := (hb k).eq_or_lt.resolve_right fun hk =>
    (sum_lt_sum (fun i _ => hb i) ⟨k,mem_univ _,hk⟩).ne et
  have e : q k / q i = count k := (div_eq_iff (q.pos i).ne').mpr eq.symm
  simp only [count,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
  refine ⟨_,?_,e⟩
  exact Nat.cast_pos (α := ℝ) |>.mp (e ▸ div_pos (q.pos k) (q.pos i))

theorem minimal_first (s : Sorted (priority q N)) (hn : 0 < N)
    (i : I) (he : defect q s (i,first hn) = 0) (k : I) : q i ≤ q k := by
  obtain ⟨n,hn,e⟩ := integer_ratio s hn i he k
  apply (one_le_div (q.pos i)).mp
  rw [e]
  exact_mod_cast hn

theorem unique_first (s : Sorted (priority q N)) (hn : 0 < N)
    {i k : I} (hi : defect q s (i,first hn) = 0) (hk : defect q s (k,first hn) = 0) : i = k := by
  have e := le_antisymm (minimal_first s hn i hi k) (minimal_first s hn k hk i)
  have eq : s.rank (i,first hn) = s.rank (k,first hn) := by
    rw [first_rank s hn i hi,first_rank s hn k hk,e]
  have h : s.ord (i,first hn) = s.ord (k,first hn) := by
    apply Fin.ext
    unfold Sorted.rank idx at eq
    exact_mod_cast add_right_cancel eq
  exact congrArg Prod.fst (s.ord.injective h)

def hit (v : ℝ) : ℝ := if v = 0 then 1 else 0

theorem rare_first (s : Sorted (priority q N)) (hn : 0 < N) (hd : Fintype.card I = d) :
    q.mean (fun i => hit (defect q s (i,first hn))) ≤ 1 / (d:ℝ) := by
  by_cases h : ∃ i, defect q s (i,first hn) = 0
  · obtain ⟨i,hi⟩ := h
    have hq := q.pos i
    have he : ∀ k, defect q s (k,first hn) = 0 ↔ k = i := fun k =>
      ⟨fun hk => unique_first s hn hk hi,fun e => e.symm ▸ hi⟩
    simp only [Law.mean,hit,he,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
    haveI : Nonempty I := ⟨i⟩
    have hp : 0 < d := hd ▸ Fintype.card_pos
    apply (le_div_iff₀ (Nat.cast_pos.mpr hp)).mpr
    have hz := sum_le_sum (s := univ) fun j _ => minimal_first s hn i hi j
    simpa [hd,mul_comm,q.total] using hz
  · push_neg at h
    simp only [hit,if_neg (h _),Law.mean_const]
    positivity

variable {Ω X Y : Type} [Fintype Ω] {p : Law Ω} {x : Ω → X} {A : Ω → Y}

theorem first_prob (s : Orders p x A N) (hn : 0 < N) (hd : ∀ y, width x A y = d) :
    p.mean (fun z => hit (D s (z,first hn))) ≤ 1 / (d:ℝ) := by
  apply le_trans (disintegrate p x A (fun y i => hit (defect (post p x A y) (s y) (i,first hn)))).le
  exact ((obs p x A).mean_mono (fun y => rare_first (s y) hn (hd y))).trans_eq
    ((obs p x A).mean_const _)

end Info.Rank.Sharp
