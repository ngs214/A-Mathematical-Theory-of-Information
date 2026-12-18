import Information.ScaleBalance
import Mathlib.Algebra.Group.Fin.Basic

/-! Finite bound in Proposition 12. Restore per-label marginals by a
uniform cyclic relabeling of the finite tuple. -/
noncomputable section
open Finset
open scoped Classical
namespace Info.Scale

variable {X Y R : Type} [Fintype X] [Fintype Y] [Fintype R] {n : ℕ+}

theorem marginal_support {p : Law X} {q : Law (Fin n → X)} (h : Marginal p q)
    {w : Fin n → X} (hw : 0 < q.p w) (i : Fin n) : 0 < p.p (w i) := by
  let g := fun x => if w i = x then (1:ℝ) else 0
  have hh (u : Fin n → X) (_ : u ∈ univ) : 0 ≤ q.p u * count u g := by
    apply mul_nonneg (q.nonneg _)
    exact sum_nonneg fun j _ => by simp [g]; split <;> norm_num
  have hp : 0 < count w g := by
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun j => g (w j)) ?_ (mem_univ i))
    · simp [g]
    · intro j _
      dsimp [g]
      split <;> norm_num
  have hs : 0 < avg q (fun u => count u g) :=
    lt_of_lt_of_le (mul_pos hw hp) (single_le_sum hh (mem_univ w))
  rw [h] at hs
  by_contra! hn
  have he := (p.nonneg _).antisymm hn
  simp [avg,g,← he] at hs

def uniform (n : ℕ+) : Law (Fin n) where
  p _ := (n.val : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have h : (n.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr n.pos).ne'
    simp [h]

theorem relabel {p : Law X} {q : Law (Fin n → X)} (h : Marginal p q)
    (i : Fin n) (g : X → ℝ) :
    avg (q.prod (uniform n)) (fun t => g (t.1 (i+t.2))) = avg p g := by
  rw [avg_prod]
  have he (w : Fin n → X) :
      avg (uniform n) (fun j => g (w (i+j))) = (n.val : ℝ)⁻¹ * count w g := by
    simp only [avg, uniform, ← mul_sum]
    exact congrArg ((n.val : ℝ)⁻¹ * ·) (Equiv.sum_comp (Equiv.addLeft i) (fun j => g (w j)))
  simp only [he]
  have hh : (n.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr n.pos).ne'
  calc
    _ = (n.val : ℝ)⁻¹ * avg q (fun w => count w g) := by
      rw [avg, avg, mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = _ := by rw [h, inv_mul_cancel_left₀ hh]

def draw (A : Chan) (n : ℕ+) (t : (Fin n → A.X → A.Y) × Fin n)
    (x : A.X × Fin n) : A.Y × Fin n := (t.1 (x.2 + t.2) x.1, x.2)

theorem draw_realizes {A : Chan} {q : Law (Fin n → A.X → A.Y)}
    (h : Marginal (opt A) q) :
    Realizes (tag A n).W (q.prod (uniform n)) (draw A n) := by
  apply realizes_test.mpr
  rintro ⟨x,i⟩ g
  rw [tag_eval, realizes_test.mp (opt_realizes A)]
  exact (relabel h i (fun f => g (f x,i))).symm

def size (f : X → Y) := (univ.image f).card
def dim (A : Chan) := min (Fintype.card A.X) (Fintype.card A.Y)
def levels (A : Chan) := Ioc (a A).val (dim A)
def tailMean (A : Chan) (n : ℕ+) (k : ℕ) := (n.val : ℝ) * avg (opt A) (wt size k)

theorem draw_bound (A : Chan) (n : ℕ+) (w : Fin n → A.X → A.Y) (j : Fin n) :
    size (draw A n (w,j)) ≤ ∑ i, size (w i) := by
  letI : DecidableEq (A.Y × Fin n) := Classical.typeDecidableEq _
  let s (i : Fin n) := (univ.image (w (i+j))).image (fun y => (y,i))
  have hc : univ.image (draw A n (w,j)) ⊆ univ.biUnion s := by
    intro y hy
    obtain ⟨⟨x,i⟩, _, rfl⟩ := mem_image.mp hy
    exact mem_biUnion.mpr ⟨i, mem_univ _,mem_image.mpr
      ⟨_,mem_image_of_mem (w (i+j)) (mem_univ x),rfl⟩⟩
  apply ((card_le_card hc).trans card_biUnion_le).trans
  have he : (∑ i, size (w (i+j))) = ∑ i, size (w i) :=
    Equiv.sum_comp (Equiv.addRight j) (fun i => size (w i))
  rw [← he]
  exact sum_le_sum fun i _ => card_image_le

theorem size_le {A : Chan} (f : A.X → A.Y) : size f ≤ dim A :=
  le_min (card_image_le.trans_eq card_univ) (card_le_univ _)

theorem size_ge {A : Chan} {f : A.X → A.Y} (h : 0 < (opt A).p f) :
    (a A).val ≤ size f := Nat.cast_le (α:=ℝ) |>.mp (rank_ge (support (opt_realizes A) h))

theorem a_le_dim (A : Chan) : (a A).val ≤ dim A := by
  obtain ⟨f,h⟩ := positive (opt A)
  exact (size_ge h).trans (size_le f)

theorem size_sum {A : Chan} {f : A.X → A.Y} (h : 0 < (opt A).p f) :
    rank f = ((a A).val : ℝ) + ∑ k ∈ levels A, wt size k f := by
  have he : (levels A).filter (fun k => k ≤ size f) = Ioc (a A).val (size f) := by
    ext k
    simp only [levels,mem_filter,mem_Ioc]
    exact ⟨fun ⟨⟨x,_⟩,y⟩ => ⟨x,y⟩, fun ⟨x,y⟩ => ⟨⟨x,y.trans (size_le f)⟩,y⟩⟩
  simp only [wt, sum_boole, he, Nat.card_Ioc, Nat.cast_sub (size_ge h)]
  change (size f : ℝ) = _
  ring

theorem avg_sum (p : Law R) (s : Finset ℕ) (f : ℕ → R → ℝ) :
    avg p (fun t => ∑ k ∈ s, f k t) = ∑ k ∈ s, avg p (f k) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem r_tails (A : Chan) (n : ℕ+) :
    (n.val : ℝ) * r A =
      (n.val : ℝ) * (a A).val + ∑ k ∈ levels A, tailMean A n k := by
  have h : r A = avg (opt A) (fun f => ((a A).val : ℝ) + ∑ k ∈ levels A, wt size k f) :=
    avg_congr _ fun _ hf => size_sum hf
  rw [h, avg_add, avg_const, avg_sum, mul_add, mul_sum]
  rfl

def limitSize (A : Chan) (n : ℕ+) :=
  n.val * (a A).val + ∑ k ∈ levels A, ⌈tailMean A n k⌉₊

theorem rounded (A : Chan) (n : ℕ+) : (b (tag A n)).val ≤ limitSize A n := by
  obtain ⟨q,hq,hb⟩ := ceil_bound (opt A) size n (levels A)
  let N : ℕ+ := ⟨limitSize A n, Nat.add_pos_left (Nat.mul_pos n.pos (a A).pos) _⟩
  suffices tag A n ≤ J N from (upper_iff _ _).mp this
  apply of_maps _ _ _ (draw_realizes hq)
  rintro ⟨w,j⟩ ht
  have hw : 0 < q.p w := pos_of_mul_pos_left ht ((uniform n).nonneg j)
  refine (draw_bound A n w j).trans ?_
  have he : ∑ i, size (w i) = n.val * (a A).val + ∑ k ∈ levels A, tail size w k := by
    apply Nat.cast_injective (R:=ℝ)
    push_cast
    calc
      _ = ∑ i, (((a A).val : ℝ) + ∑ k ∈ levels A, wt size k (w i)) :=
        sum_congr rfl fun i _ => size_sum (marginal_support hq hw i)
      _ = _ := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_comm]
        simp only [tail_eq,count]
  rw [he]
  exact Nat.add_le_add_left (sum_le_sum (hb _ hw)) _

theorem tail_bound (A : Chan) (n : ℕ+) :
    ((b (tag A n)).val : ℝ) - n.val * r A ≤
      ∑ k ∈ levels A, ((⌈tailMean A n k⌉₊ : ℝ) - tailMean A n k) := by
  have he : ((b (tag A n)).val : ℝ) ≤ (limitSize A n : ℝ) := Nat.cast_le.mpr (rounded A n)
  unfold limitSize at he
  push_cast at he
  rw [r_tails, sum_sub_distrib]
  linarith

theorem b_tag_upper (A : Chan) (n : ℕ+) :
    ((b (tag A n)).val : ℝ) - n.val * r A ≤ (dim A : ℝ) - (a A).val := by
  apply (tail_bound A n).trans
  calc
    _ ≤ ∑ _ ∈ levels A, (1:ℝ) := by
      apply sum_le_sum
      intro k _
      have hp : 0 ≤ tailMean A n k := by
        apply mul_nonneg (Nat.cast_nonneg _)
        exact sum_nonneg fun i _ => mul_nonneg ((opt A).nonneg i)
          (by unfold wt; split <;> norm_num)
      linarith [Nat.ceil_lt_add_one hp]
    _ = _ := by simp [levels, Nat.cast_sub (a_le_dim A)]

theorem integer_tails (A : Chan) (n : ℕ+)
    (h : ∀ k ∈ levels A, ∃ m : ℕ, tailMean A n k = m) :
    ((b (tag A n)).val : ℝ) = n.val * r A := by
  have he := tail_bound A n
  have hz : (∑ k ∈ levels A, ((⌈tailMean A n k⌉₊ : ℝ) - tailMean A n k)) = 0 := by
    apply sum_eq_zero
    intro k hk
    obtain ⟨m,hm⟩ := h k hk
    simp [hm]
  rw [hz] at he
  exact le_antisymm (sub_nonpos.mp he) (b_tag_lower A n)

end Info.Scale
