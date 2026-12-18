import Information.BlockOrbit
noncomputable section
open Finset
open scoped Classical
namespace Info.Block
variable {n m : ℕ}

def tailSet (d : Fin m → Y (n+1)) (x : X n) :=
  univ.filter fun i => correct x (fun j => d i j.succ)

theorem count_suffix (d : Fin m → Y (n+1)) :
    ∑ x, (tailSet d x).card = m * 3^n := by
  simp only [tailSet,card_filter]
  rw [sum_comm]
  simp_rw [← card_filter,column]
  simp

def starts (s : Finset Point) := univ.filter fun E : Pair4 => ∃ i ∈ s, i ∈ E.val

theorem short : ∀ s : Finset Point, (starts s).card ≤ 3+s.card := by decide

theorem first_bound (d : Fin m → Y (n+1)) (x : X n) :
    (univ.filter fun E : Pair4 => ∃ i, correct (Fin.cons E x : X (n+1)) (d i)).card ≤
    3+(tailSet d x).card := by
  let s := (tailSet d x).image fun i => d i 0
  apply le_trans _ ((short s).trans (Nat.add_le_add_left card_image_le 3))
  apply card_le_card
  intro E hE
  obtain ⟨i,hi⟩ := (mem_filter.mp hE).2
  rw [correct,Fin.forall_fin_succ] at hi
  simp only [Fin.cons_zero,Fin.cons_succ] at hi
  exact mem_filter.mpr ⟨mem_univ _,d i 0,mem_image.mpr ⟨i,mem_filter.mpr
    ⟨mem_univ _,hi.2⟩,rfl⟩,hi.1⟩

theorem coverage_gap (d : Fin m → Y (n+1)) :
    (covered d).card ≤ 6^n * 3 + m*3^n := by
  rw [covered,card_filter,← (Fin.consEquiv (n:=n) (fun _ => Pair4)).sum_comp,
    Fintype.sum_prod_type,sum_comm]
  have hh := sum_le_sum (s:=univ) (fun x _ => first_bound d x)
  rw [sum_add_distrib,count_suffix,sum_const,card_univ,states,smul_eq_mul] at hh
  exact (by simp only [← card_filter];exact hh)

theorem closing_gap {n : ℕ} (hn : 0 < n) :
    1/6 ≤ 1-S n (2^n) ∧ 1/6 ≤ loss 1 (idChan (Fin (2^n))) (W n) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨d,hd,_⟩ := best (n+1) (2^(n+1))
  rw [simulation _ _ (by positivity),and_self,← hd]
  have h := coverage_gap d
  have he : 2^(n+1)*3^n = 2*6^n := by rw [pow_succ,mul_comm (2^n) 2,mul_assoc,← mul_pow,show 2*3=6 by rfl]
  rw [he] at h
  have h' : ((covered d).card:ℝ) ≤ (6:ℝ)^n * 3 + 2*6^n := by exact_mod_cast h
  unfold rate
  rw [le_sub_comm,div_le_iff₀ (by positivity),pow_succ (6:ℝ)]
  linarith

theorem single : S 1 2 = 5/6 := by
  let d : Fin 2 → Y 1 := fun i _ => i.castLE (by decide)
  have hh : (covered d).card = 5 := by
    have he : covered d = univ.filter (fun x : X 1 => ∃ i, d i 0 ∈ (x 0).val) := by
      ext x
      simp [covered,correct,Fin.forall_fin_one]
    rw [he]
    unfold d
    decide
  have hl := optimal d
  rw [rate,hh] at hl
  have hu := (closing_gap (n:=1) (by decide)).1
  norm_num at hl hu
  linarith
end Info.Block
