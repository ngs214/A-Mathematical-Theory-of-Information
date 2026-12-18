import Information.AggLight
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Rank.Sharp

variable {N m d : ℕ}

def tail (ε v : ℝ) := if ε < |v| then (1:ℝ) else 0
def T (m N : ℕ) := (h N - h (N/m)) / (4*h N)

theorem harmonic_tail (_hm : 0 < m) (hn : 0 < N) :
    (aux hn).mean (fun j => if N / m ≤ j.val then 1 else 0) =
      (h N - h (N/m)) / h N := by
  have hk : N/m ≤ N := Nat.div_le_self _ _
  have e : (aux hn).mean (fun j => if j.val < N / m then 1 else 0) = h (N/m) / h N := by
    simp only [Law.mean,aux,mul_ite,mul_one,mul_zero,idx]
    rw [Fin.sum_univ_eq_sum_range (fun k => if k < N/m then 1 / ((k:ℝ)+1) / h N else 0),
      ← sum_filter]
    have he : (range N).filter (fun k => k < N/m) = range (N/m) := by
      ext k
      simp
      omega
    rw [he,← sum_div,h_eq_range (N/m)]
  have h' := (aux hn).mean_add (fun j => if N / m ≤ j.val then 1 else 0)
    (fun j => if j.val < N / m then 1 else 0)
  have f (j : Fin N) : (if N / m ≤ j.val then (1:ℝ) else 0) +
      (if j.val < N / m then 1 else 0) = 1 := by split_ifs <;> norm_num <;> omega
  simp only [f,Law.mean_const,e] at h'
  rw [sub_div,div_self (h_pos hn).ne']
  linarith

def light_event (z : Option (Fin m) × Fin N) : ℝ :=
  if z.1 = none then 0 else if N/m ≤ z.2.val then 1 else 0

theorem light_probability (hm : 0 < m) (hn : 0 < N) :
    ((lights hm).pair (aux hn)).mean light_event = T m N := by
  rw [Law.pair_mean,Law.mean,Fintype.sum_option]
  simp only [light_event,if_true,Law.mean_const,Option.some_ne_none,if_false,harmonic_tail hm hn,
    mul_zero,zero_add,lights,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,T]
  have := h_pos hn
  field_simp
  ring

theorem tail_lower (hm : 0 < m) (hn : 0 < N) :
    ∃ u : Trial (m+1) N, T m N ≤ u.measure hn (tail 1) := by
  have e : ∃ u : Trial (Fintype.card (Option (Fin m))) N, T m N ≤ u.measure hn (tail 1) := by
    refine ⟨perfect (lights hm) N,?_⟩
    rw [← light_probability hm hn]
    apply Law.mean_mono
    rintro ⟨i,j⟩
    cases i with
    | none => simp only [light_event,if_true,tail]; split <;> norm_num
    | some i =>
      simp only [light_event,Option.some_ne_none,if_false]
      split
      · next h =>
        apply le_of_eq
        have hk := light_error hm (orders (lights hm) id id N)
          (orders (lights hm) id (blind _) N) i j h
        exact (if_pos (hk.trans_le (le_abs_self _))).symm
      · unfold tail; split <;> norm_num
  rw [Fintype.card_option,Fintype.card_fin] at e
  exact e

end Info.Rank.Sharp
