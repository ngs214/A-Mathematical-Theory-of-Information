import Information.AggStrict
import Information.RankLow
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Rank.Sharp

variable {I : Type} [Fintype I] {N m d : ℕ}

def blind (I : Type) : I → Unit := fun _ => ()

def blindEquiv (y : Values (blind I)) : I ≃ Row id (blind I) y :=
  ⟨fun i => ⟨i,⟨i,Subsingleton.elim _ _⟩,rfl⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩

theorem blind_prob (p : Law I) (i : I) : prob p id (blind I) i = p i := by
  rw [prob_eq]
  simp [atom,blind,p.total]

theorem blind_post (p : Law I) (y : Values (blind I)) (i : I) :
    post p id (blind I) y (blindEquiv y i) = p i := by
  have e : y = (tag id (blind I) i).1 := Subsingleton.elim _ _
  rw [e]
  exact blind_prob p i

def lights (hm : 0 < m) : Law (Option (Fin m)) where
  mass i := if i = none then 3/4 else 1 / (4 * (m:ℝ))
  pos i := by split <;> positivity
  total := by
    rw [Fintype.sum_option]
    simp
    field_simp
    ring

theorem light_count {q : Law I} (w : Sorted (priority q N)) (e : Option (Fin m) ≃ I)
    (x : I) (j : Fin N) (he : ∀ k : Fin m, q (e k) = q x) :
    w.rank (x,j) ≤ N + (m:ℝ)*idx j := by
  rw [w.count,Fintype.sum_prod_type,← e.sum_comp,Fintype.sum_option]
  apply add_le_add
  · exact (sum_le_sum (g := fun _ => (1:ℝ)) (fun k _ => by split <;> norm_num)).trans_eq
      (by simp)
  · have ek : (m:ℝ)*idx j = ∑ _ : Fin m, idx j := by simp
    rw [ek]
    apply sum_le_sum
    intro k _
    have hp : 0 < priority q N (x,j) := div_pos (q.pos _) (idx_pos _)
    apply le_of_mul_le_mul_right _ hp
    have ht : idx j * priority q N (x,j) = q (e k) := by
      rw [he]
      exact mul_div_cancel₀ _ (idx_pos j).ne'
    rw [ht]
    refine row_count _ hp.le (q.pos (e k)).le ?_
    intro l h
    rw [mul_comm]
    exact (le_div_iff₀ (idx_pos l)).mp (w.sorted h)

theorem blind_rank {p : Law I} {Y : Type} {A : I → Y} (w : Orders p id A N)
    (e : Option (Fin m) ≃ I) (i : I) (j : Fin N)
    (g : ∀ y, I ≃ Row id A y) (hg : ∀ y k, post p id A y (g y k) = p k)
    (hi : prob p id A i = p i) (he : ∀ k : Fin m, p (e k) = p i) :
    R w (i,j) ≤ N + (m:ℝ)*idx j := by
  let z := tag id A i
  refine light_count (w z.1) (e.trans (g z.1)) z.2 j ?_
  intro k
  change post p id A z.1 (g z.1 (e k)) = prob p id A i
  rw [hg,hi,he]

theorem light_bound (hm : 0 < m)
    (s : Orders (lights hm) id (blind (Option (Fin m))) N)
    (i : Fin m) (j : Fin N) : R s (some i,j) ≤ N + (m:ℝ)*idx j := by
  exact blind_rank s (Equiv.refl _) (some i) j blindEquiv (blind_post _) (blind_prob _ _) (fun k => by simp [lights])

theorem light_error (hm : 0 < m)
    (s : Orders (lights hm) id id N)
    (t : Orders (lights hm) id (blind (Option (Fin m))) N)
    (i : Fin m) (j : Fin N) (he : N / m ≤ j.val) : 1 < err s t (some i,j) := by
  have k : (N:ℝ) < (m:ℝ)*idx j := by
    have h : N < m*(j.val+1) := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_of_le he)
    unfold idx
    exact_mod_cast h
  have hR := light_bound hm t i j
  rw [err_eq,perfect_D,sub_zero]
  apply (rpow_lt_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp
  rw [rpow_one,D_power,blind_prob]
  have hp := R_pos t (some i,j)
  rw [lt_div_iff₀ hp]
  change 2 * R t (some i,j) < idx j / lights hm (some i)
  simp only [lights,Option.some_ne_none,if_false,div_div_eq_mul_div,div_one]
  linarith

end Info.Rank.Sharp
