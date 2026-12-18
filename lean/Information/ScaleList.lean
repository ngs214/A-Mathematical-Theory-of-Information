import Information.ScaleWindow
import Mathlib.Data.Fin.Tuple.Sort

/-! List thresholds, comparisons.tex:161–171, 312–355.
  The order is fixed by sorting each full likelihood column once. -/
noncomputable section
open Finset
open scoped Classical
namespace Info.Scale
variable {M : ℕ+} {L : ℕ} {A : Chan}

def ord (w : Fin M → ℝ) := (Tuple.sort fun i => -w i).symm
def first (w : Fin M → ℝ) (L : ℕ) := univ.filter fun i => (ord w i).val < L

theorem first_card (w : Fin M → ℝ) (L : ℕ) :
    (first w L).card = min L M.val := by
  have he : (first w L).image (fun i => (ord w i).val) = range (min L M.val) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (lt_min (mem_filter.mp hj).2 (ord w j).isLt)
    · intro hi
      obtain ⟨h,h'⟩ := lt_min_iff.mp (mem_range.mp hi)
      exact mem_image.mpr ⟨(ord w).symm ⟨i,h'⟩, by simp [first,h],by simp⟩
  have hh := congrArg card he
  rw [card_image_of_injective _ (show Function.Injective (fun i => (ord w i).val) from Fin.val_injective.comp (ord w).injective),card_range] at hh
  exact hh

theorem ord_anti (w : Fin M → ℝ) {i j : Fin M} (h : ord w i ≤ ord w j) :
    w j ≤ w i := by
  have hh := Tuple.monotone_sort (fun i => -w i) h
  simp only [Function.comp_apply,ord,Equiv.apply_symm_apply,neg_le_neg_iff] at hh
  exact hh

theorem first_max (w : Fin M → ℝ) (h : ∀ i, 0 ≤ w i) (s : Finset (Fin M)) (hs : s.card ≤ L) :
    ∑ i ∈ s, w i ≤ ∑ i ∈ first w L, w i := by
  by_cases hl : L < M.val
  · let t := first w L
    let u := (ord w).symm ⟨L,hl⟩
    have hu : (ord w u).val = L := by simp [u]
    have h1 (i : Fin M) : (if i ∈ s then w i else 0) ≤
        (if i ∈ t then w i else 0) + (if i ∈ s then w u else 0) - (if i ∈ t then w u else 0) := by
      by_cases ht : i ∈ t
      · have hi : w u ≤ w i := ord_anti w (Fin.le_def.mpr ((mem_filter.mp ht).2.le.trans_eq hu.symm))
        by_cases hh : i ∈ s <;> simp [ht,hh] <;> linarith
      · have hi : w i ≤ w u := by
          apply ord_anti
          exact Fin.le_def.mpr (hu.le.trans (le_of_not_gt fun hx => ht (mem_filter.mpr ⟨mem_univ _,hx⟩)))
        by_cases hh : i ∈ s <;> simp [ht,hh] <;> linarith
    have h2 := sum_le_sum (s:=univ) fun i _ => h1 i
    simp only [sum_sub_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul,t,first_card,min_eq_left hl.le] at h2
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs : (s.card:ℝ) ≤ L) (h u)]
  · apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => h i)
    exact fun i _ => mem_filter.mpr ⟨mem_univ _,(ord w i).isLt.trans_le (le_of_not_gt hl)⟩

def col (A : Chan) (e : Fin M → A.X) (y : A.Y) (i : Fin M) := (A.W (e i)).p y

def keep (A : Chan) (e : Fin M → A.X) (L : ℕ) (y : A.Y) := first (col A e y) L

def listHit (A : Chan) (e : Fin M → A.X) (D : A.Y → Finset (Fin M)) :=
  (∑ y, ∑ i ∈ D y, col A e y i) / M.val

def lists (A : Chan) (M : ℕ+) (L : ℕ) :=
  peak fun e : Fin M → A.X => listHit A e (keep A e L)

theorem keep_card (A : Chan) (e : Fin M → A.X) (L : ℕ) (y : A.Y) :
    (keep A e L y).card ≤ L := (first_card _ _).le.trans (min_le_left _ _)

theorem lists_best (A : Chan) (M : ℕ+) (L : ℕ) :
    (∃ e : Fin M → A.X, lists A M L = listHit A e (keep A e L)) ∧
    (∀ (e : Fin M → A.X) (D : A.Y → Finset (Fin M)),
      (∀ y, (D y).card ≤ L) → listHit A e D ≤ lists A M L) := by
  refine ⟨at_peak _,fun e D hd => ?_⟩
  apply le_trans _ (le_peak (fun e : Fin M → A.X => listHit A e (keep A e L)) e)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun y _ => first_max _ (fun _ => Law.nonneg _ _) _ (hd y)

def encoded (A : Chan) (e : Fin M → A.X) : Chan :=
  ⟨Fin M,A.Y,A.W ∘ e⟩

theorem encoded_le (A : Chan) (e : Fin M → A.X) : encoded A e ≤ A :=
  recode e id fun _ _ => rfl

def listTask (A : Chan) (D : A.Y → Finset (Fin M)) : Task (Fin M) A.Y where
  prior := uniform M
  reward i y := if i ∈ D y then 1 else 0
  bound _ _ := by split <;> simp

theorem list_dot (A : Chan) (e : Fin M → A.X) (D : A.Y → Finset (Fin M)) :
    dot (listTask A D).matrix (encoded A e).W = listHit A e D := by
  unfold dot listHit
  rw [sum_comm,div_eq_mul_inv,mul_comm,mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [Task.matrix,listTask,uniform,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    ← sum_filter,filter_mem_eq_inter,univ_inter,col,encoded,Function.comp_apply,← mul_sum]

theorem list_unit (A : Chan) (M : ℕ+) (L : ℕ) : lists A M L ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨e,h⟩ := (lists_best A M L).1
  rw [h]
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Law.nonneg _ _)
      (Nat.cast_nonneg _)
  · rw [← list_dot]
    exact task_bound (encoded A e) _

theorem label_budget (D : A.Y → Finset (Fin M)) (hd : ∀ y, (D y).card ≤ L) (n : ℕ+) :
    H (J n).W (listTask A D).matrix ≤ n.val * (L / (M.val:ℝ)) := by
  let F := (listTask A D).matrix
  obtain ⟨e,d,he⟩ := achieve (J n) F
  apply he.le.trans
  let s := univ.biUnion fun j => D (d j)
  have hs : s.card ≤ n.val * L := by
    refine card_biUnion_le.trans ?_
    apply (sum_le_sum (s:=univ) (fun j _ => hd (d j))).trans
    change (∑ _j : Fin n, L) ≤ _
    simp
  have hh (i : Fin M) : avg ((J n).W (e i)) (F i ∘ d) ≤
      if i ∈ s then (M.val : ℝ)⁻¹ else 0 := by
    have he' : avg ((J n).W (e i)) (F i ∘ d) = F i (d (e i)) := by
      simp [J,avg,idChan,Law.pure,ite_mul]
    rw [he']
    by_cases hi : i ∈ D (d (e i))
    · have hi' : i ∈ s := mem_biUnion.mpr ⟨e i,mem_univ _,hi⟩
      simp [hi',F,listTask,Task.matrix,uniform,hi]
    · simp [F,listTask,Task.matrix,uniform,hi]
      split <;> positivity
  apply (sum_le_sum (s:=univ) (fun i _ => hh i)).trans
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,div_eq_mul_inv,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

theorem lists_sim (A : Chan) (M : ℕ+) (L : ℕ) (n : ℕ+) :
    lists A M L ≤ simErr A n + n.val * (L / (M.val:ℝ)) := by
  obtain ⟨e,he⟩ := (lists_best A M L).1
  let D := keep A e L
  have hu := label_budget D (keep_card A e L) n
  have hh := (unrestricted (J n).W A.W).2.1 (Fin M) A.Y |>.1 (listTask A D)
  have hm : listHit A e D ≤ H A.W (listTask A D).matrix := by
    rw [← list_dot]
    exact through _ (encoded_le _ _)
  rw [he]
  exact hm.trans ((sub_le_iff_le_add.mp hh).trans (add_le_add le_rfl hu))

end Info.Scale
