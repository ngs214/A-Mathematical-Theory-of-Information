import Information.ScaleIntervals
import Information.ScaleOverlap

noncomputable section
open Finset
open scoped Classical
namespace Info.Scale

/-- The reverse direction in operations.tex:226–230. -/
theorem to_maps {A : Chan} {n : ℕ+} (h : A ≤ J n) :
    ∃ (R : Type) (_ : Fintype R) (p : Law R) (f : R → A.X → A.Y),
      Realizes A.W p f ∧ ∀ i, size (f i) ≤ n.val := by
  change Sim (idChan (Fin n)) A.W at h
  obtain ⟨R,fr,p,e,d,h⟩ := h
  refine ⟨R, fr,p,fun r => d r ∘ e r,?_,fun i => ?_⟩
  · intro x y
    rw [h]
    simp only [map_id]
    simp [Law.map,mul_ite]
  · unfold size
    rw [← image_image]
    exact card_image_le.trans ((card_le_univ _).trans_eq (Fintype.card_fin _))

def erasure : Channel (Fin 3) (Fin 4) := fun i =>
  { p := fun y => (if i.castSucc = y then 1/2 else 0) + (if y = 3 then 1/2 else 0)
    nonneg := by intro y; split <;> split <;> norm_num
    total := by rw [sum_add_distrib]; simp; norm_num }

def E : Chan := ⟨Fin 3, Fin 4, erasure⟩

theorem cast_ne (i : Fin 3) : i.castSucc ≠ 3 := by revert i; decide

theorem erasure_e (i : Fin 3) : (erasure i).p 3 = 1/2 := by simp [erasure, cast_ne]
theorem erasure_i (i : Fin 3) : (erasure i).p i.castSucc = 1/2 := by simp [erasure, cast_ne]

theorem a_E : a E = 1 := by
  apply PNat.eq
  have hs : (best E).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact best_sep E i hi j hj (3:Fin 4)
      (show 0 < (erasure i).p 3 by rw [erasure_e]; norm_num)
      (show 0 < (erasure j).p 3 by rw [erasure_e]; norm_num)
  exact Nat.le_antisymm hs (a E).pos

def fair : Law (Fin 2) where
  p _ := 1/2
  nonneg _ := by norm_num
  total := by norm_num

def emap (b : Fin 2) (x : Fin 3) : Fin 4 := if b = 0 then x.castSucc else 3

theorem emap_ok : Realizes E.W fair emap := by
  intro i y
  change (erasure i).p y = _
  change Fin 3 at i
  change Fin 4 at y
  simp [erasure,Law.map,Fin.sum_univ_two,emap,fair,eq_comm]
  split_ifs <;> rfl

theorem esize (f : Fin 3 → Fin 4) : size f = (univ.image f).card := by
  unfold size
  congr 2
  exact Subsingleton.elim _ _

theorem r_E_le : r E ≤ 2 := by
  apply (r_le emap_ok).trans
  have h0 : size (emap 0) = 3 := by rw [esize]; decide
  have h1 : size (emap 1) = 1 := by rw [esize]; decide
  unfold avg
  rw [Fin.sum_univ_two]
  change (1:ℝ)/2 * (size (emap 0) : ℝ) + (1:ℝ)/2 * size (emap 1) ≤ _
  rw [h0,h1]
  norm_num

def valid (f : Fin 3 → Fin 4) := ∀ i, f i = i.castSucc ∨ f i = 3
def correct (f : Fin 3 → Fin 4) : ℕ := ∑ i, if f i = i.castSucc then 1 else 0

theorem enum_E :
    ∀ f : Fin 3 → Fin 4, (∀ i, f i = i.castSucc ∨ f i = 3) →
      correct f + (if f 0 = 3 then 1 else 0) ≤ (univ.image f).card ∧
      ((univ.image f).card ≤ 2 → correct f ≤ 1) := by
  decide

variable {R : Type} [Fintype R] {p : Law R} {f : R → Fin 3 → Fin 4}

theorem valid_E (h : Realizes E.W p f) (i : R) (hi : 0 < p.p i) : valid (f i) := by
  intro x
  have hu := support (A:=E) h hi x
  change 0 < (erasure x).p (f i x) at hu
  by_contra! he
  simp [erasure,Ne.symm he.1,he.2] at hu

theorem avg_correct (h : Realizes E.W p f) :
    avg p (fun i => (correct (f i) : ℝ)) = 3/2 := by
  have hi (x : Fin 3) : (∑ i, p.p i * (if f i x = x.castSucc then (1:ℝ) else 0)) = 1/2 := by
    have he := (h x x.castSucc).symm.trans (erasure_i x)
    simp [Law.map,mul_ite] at he ⊢
    refine Eq.trans ?_ he
    apply sum_congr rfl
    intro i _
    split_ifs <;> rfl
  simp only [avg,correct,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum]
  rw [sum_comm]
  simp only [hi]
  norm_num

theorem r_E_ge : 2 ≤ r E := by
  let p := opt E
  have he := opt_realizes E
  have hh : avg p (fun f => if f (0:Fin 3) = (3:Fin 4) then 1 else 0) = 1/2 := by
    have h := (he (0:Fin 3) (3:Fin 4)).symm.trans (erasure_e 0)
    simp [Law.map,avg,mul_ite,id,p] at h ⊢
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro f _
    split_ifs <;> rfl
  have hm : avg p (fun f => (correct f : ℝ) + if f (0:Fin 3) = (3:Fin 4) then 1 else 0) ≤ r E := by
    apply avg_mono
    intro f hf
    have h := (enum_E f (valid_E he _ hf)).1
    change _ ≤ (size f : ℝ)
    rw [esize]
    by_cases hv : f (0:Fin 3) = (3:Fin 4) <;> simp [hv] at h ⊢ <;> exact_mod_cast h
  rw [avg_add,hh,show avg p (fun f => (correct f : ℝ)) = 3/2 from avg_correct he] at hm
  linarith

theorem not_two_E : ¬ E ≤ J 2 := by
  intro h
  obtain ⟨R,fr,p,f,hf,hb⟩ := to_maps h
  change R → Fin 3 → Fin 4 at f
  have he : avg p (fun i => (correct (f i) : ℝ)) ≤ 1 := by
    rw [← avg_const p 1]
    apply avg_mono
    intro i hi
    have hu := (enum_E (f i) (valid_E hf i hi)).2
    have hg : size (f i) ≤ 2 := hb i
    rw [esize] at hg
    exact_mod_cast hu hg
  linarith [avg_correct hf]

theorem b_E : b E = 3 := by
  apply PNat.eq
  have hl : ¬ b E ≤ 2 := fun hh => not_two_E ((upper_iff _ _).mpr hh)
  have hu := (upper_iff E 3).mp (of_maps _ _ _ emap_ok (fun i _ => by
    exact card_image_le.trans_eq (card_univ.trans (Fintype.card_fin 3))))
  change ¬ (b E).val ≤ 2 at hl
  change (b E).val ≤ 3 at hu
  change (b E).val = 3
  omega

def encE (b : Fin 2) (x : Fin 3 × Fin 2) : Fin 4 :=
  if x.2 = b then x.1.castSucc else 3

def decE (b : Fin 2) (y : Fin 4) : Fin 4 × Fin 2 :=
  (y, if y = 3 then 1-b else b)

theorem borrow_E : tag E 2 ≤ J 4 := by
  change Sim (idChan (Fin 4)) (tag E 2).W
  refine ⟨Fin 2,inferInstance,fair,encE,decE,?_⟩
  rintro ⟨x,v⟩ ⟨y,k⟩
  rw [tag_law,Fin.sum_univ_two,map_id,map_id]
  letI : DecidableEq (Fin 4 × Fin 2) := Classical.typeDecidableEq _
  change (erasure x).p y * (idChan (Fin 2) v).p k =
    1/2 * (if decE 0 (encE 0 (x,v)) = (y,k) then 1 else 0) +
    1/2 * (if decE 1 (encE 1 (x,v)) = (y,k) then 1 else 0)
  change Fin 2 at v k
  change Fin 3 at x
  change Fin 4 at y
  fin_cases v <;> fin_cases k <;>
    norm_num [erasure,decE,encE,idChan,Law.pure,cast_ne,eq_comm,Fin.reduceSub,fair] <;>
    split_ifs <;> ring

theorem ternary_erasure :
    r E = 2 ∧ a E = 1 ∧ b E = 3 ∧ tag E 2 ≤ J 4 ∧ ¬ E ≤ J 2 :=
  ⟨le_antisymm r_E_le r_E_ge,a_E,b_E,borrow_E,not_two_E⟩

end Info.Scale
