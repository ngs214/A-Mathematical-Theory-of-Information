import Information.Retained

noncomputable section
open Finset
open scoped Classical
namespace Info.Scale.Retained
variable {N b : ℕ}

def wins (a : Labels N b) (i : Fin N) (s : Plan N b) :=
  a i ∈ (s i).val ∧ ∀ j, j < i → a j ∉ (s j).val

def before (a : Labels N b) (i : Fin N) (s : Plan N b) : ℝ :=
  ok a i s - ∑ j ∈ univ.erase i, ok a i s * ok a j s

lemma bound_win (a : Labels N b) (i : Fin N) (s : Plan N b) :
    before a i s ≤ if wins a i s then 1 else 0 := by
  have hp (j : Fin N) : 0 ≤ ok a j s := by unfold ok coin; split <;> norm_num
  unfold before
  by_cases hi : a i ∈ (s i).val
  · have ho : ok a i s = 1 := if_pos hi
    rw [ho]
    split
    · exact sub_le_self _ (sum_nonneg fun j _ => by simpa using hp j)
    · rename_i h
      obtain ⟨j,hj,hj'⟩ : ∃ j, j < i ∧ a j ∈ (s j).val := by
        simp [wins,hi] at h; exact h
      have hm := single_le_sum (s:=univ.erase i) (f:=fun j => 1 * ok a j s)
        (fun j _ => by simpa using hp j) (mem_erase.mpr ⟨hj.ne,mem_univ _⟩)
      dsimp only at hm
      rw [show ok a j s = 1 from if_pos hj',one_mul] at hm
      exact sub_nonpos.mpr hm
  · simp [show ok a i s = 0 from if_neg hi,wins,hi]

lemma mean_before (a : Labels N b) (i : Fin N) :
    avg (lottery N b) (before a i) =
      1/(2:ℝ)^b * (1 - ((N:ℝ)-1)/(2:ℝ)^b) := by
  have hn : 1 ≤ N := Nat.one_le_of_lt i.isLt
  calc
    _ = avg (lottery N b) (ok a i) -
        ∑ j ∈ univ.erase i, avg (lottery N b) (fun s => ok a i s * ok a j s) := by
      simp only [avg,before,mul_sub,mul_sum,sum_sub_distrib]
      rw [sum_comm (s:=univ (α:=Plan N b)) (t:=univ.erase i)]
    _ = _ := by
      rw [ok_avg,sum_congr rfl (g:=fun _ => (1/(2:ℝ)^b)*(1/(2:ℝ)^b))
        (fun j hj => clash a (mem_erase.mp hj).1.symm),sum_const,nsmul_eq_mul,
        card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,Nat.cast_sub hn,Nat.cast_one]
      ring

def relabel (s : Plan N b) (i : Fin N) : ↥(s i).val ≃ Fin (powTwo (i.val+1)) :=
  equivFinOfCardEq (s i).property

def decode [NeZero N] (s : Plan N b) (a : Labels N b) : Block N :=
  let t := univ.filter fun j => a j ∈ (s j).val
  if h : t.Nonempty then
    let i := t.min' h
    ⟨i, relabel s i ⟨a i,(mem_filter.mp (t.min'_mem h)).2⟩⟩
  else ⟨0,0⟩

lemma decode_wins [NeZero N] (s : Plan N b) (a : Labels N b) {i : Fin N} (h : wins a i s) :
    decode s a = ⟨i,relabel s i ⟨a i,h.1⟩⟩ := by
  let t := univ.filter fun j => a j ∈ (s j).val
  have hi : i ∈ t := mem_filter.mpr ⟨mem_univ _,h.1⟩
  have hn : t.Nonempty := ⟨i,hi⟩
  have hm : t.min' hn = i := (t.min'_le i hi).eq_of_not_lt
    (fun hl => h.2 _ hl (mem_filter.mp (t.min'_mem hn)).2)
  unfold decode
  dsimp only
  rw [dif_pos hn]
  subst i
  rfl

theorem before_interference (A : Chan) (k b : ℕ) (e : Fin (powTwo (k+b)) → A.X)
    (d : A.Y → Fin (powTwo (k+b))) :
    avg (Info.uniform (Sub k b)) (fun s =>
      (∑ y, coin s (d y) * (A.W (e (d y))).p y) / (2:ℝ)^k) =
        hit A (powTwo (k+b)) e d := by
  unfold avg hit
  simp_rw [← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]
  have H (y : A.Y) : ∑ s : Sub k b,
      (Info.uniform _).p s * (coin s (d y) * (A.W (e (d y))).p y) =
       1/(2:ℝ)^b * (A.W (e (d y))).p y := by
    rw [← acceptance (k:=k) (b:=b) (d y)]
    simp only [avg,sum_mul,mul_assoc]
  simp_rw [H]
  rw [show (powTwo (k+b)).val = 2^(k+b) by rfl]
  simp only [← mul_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  ring

end Info.Scale.Retained
