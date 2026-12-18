import Information.ScaleFour

noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Scale

def units (x : Fin 3) (u : Fin 4) : ℕ := if u = x.castSucc then 2 else if u = 3 then 1 else 0
def erasePay (x : Fin 3) (u : Fin 4) := (units x u : ℝ)/6

theorem erase_pay_two : value (J 2) erasePay = 2/3 := by
  have he (e : Fin 3 → Fin 2) (d : Fin 2 → Fin 4) :
      gain (J 2) erasePay e d = (∑ i, (units i (d (e i)):ℝ))/6 := by
    simp [gain,avg,J,idChan,Law.pure,erasePay,ite_mul,sum_div]
  have hu : ∀ (e : Fin 3 → Fin 2) (d : Fin 2 → Fin 4), ∑ i, units i (d (e i)) ≤ 4 := by decide
  apply le_antisymm
  · obtain ⟨e,d,h⟩ := achieve (J 2) erasePay
    rw [h,he]
    have hb : ∑ i, (units i (d (e i)):ℝ) ≤ 4 := by exact_mod_cast hu e d
    linarith
  · let e : Fin 3 → Fin 2 := fun x => if x=0 then 0 else 1
    let d : Fin 2 → Fin 4 := fun i => if i=0 then 0 else 3
    apply le_trans _ (gain_le _ _ e d)
    rw [he,← Nat.cast_sum,show ∑ i, units i (d (e i)) = 4 by decide]
    norm_num

theorem erase_pay_self : gain E erasePay id id = 3/4 := by
  have he (x : Fin 3) : avg (E.W x) (erasePay x) = 1/4 := by
    simp [avg,E,erasure,add_mul,ite_mul,sum_add_distrib,erasePay,units,cast_ne,Ne.symm (cast_ne x)]
    <;> norm_num
  change (∑ i : Fin 3, avg (E.W i) (erasePay i)) = 3/4
  simp_rw [he]
  norm_num [E]

theorem erase_intervals :
    {z | ∃ f, references.Cal f ∧ f E = z} = Set.Icc (1:ℝ) 3 ∧
    {z | ∃ f, M f ∧ f E = z} = Set.Icc (1:ℝ) 2 ∧
    (∀ f, M f → f E ≤ f (J 2)) ∧ value (J 2) erasePay < value E erasePay := by
  rw [exact_interval,additive_interval,a_E,b_E,r_E_le.antisymm r_E_ge]
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · intro f hf
    rw [show f (J 2) = 2 by simpa [references] using hf.1.2 2]
    exact (weak_bounds E (additive_weak hf)).2.trans r_E_le
  · rw [erase_pay_two]
    exact (show (2:ℝ)/3 < 3/4 by norm_num).trans_le
      (erase_pay_self.ge.trans (gain_le _ _ _ _))

theorem bit_iteration {S : Set Chan} (h : ∀ A ∈ S, tag A 2 ∈ S) (A : Chan) (ha : A ∈ S) (j : ℕ) :
    ∃ B ∈ S, equiv B (tag A (powTwo j)) := by
  induction j with
  | zero => exact ⟨A,ha,eqv_symm (one_tag A)⟩
  | succ j ih =>
    obtain ⟨B,hB,hE⟩ := ih
    have he : powTwo (j+1) = powTwo j * 2 := by apply PNat.eq;simp [powTwo,pow_succ]
    rw [he]
    exact ⟨_,h B hB,eqv_trans ⟨tag_mono _ hE.1,tag_mono _ hE.2⟩ (tag_twice _ _ _)⟩

theorem bit_tight {S : Set Chan} (h : ∀ A ∈ S, tag A 2 ∈ S) (k : Next S) : Tight S := by
  intro A ha
  apply le_antisymm _ (a_le_r A)
  by_contra! hlt
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt
    (1 / (r A - ((a A).val : ℝ))) one_lt_two
  obtain ⟨B,hB,he⟩ := bit_iteration h A ha j
  have hh := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hj
  have hc := k B hB
  rw [a_congr he] at hc
  rcases hc with hl|hl
  · have hg := reference_bound (he.2.trans hl)
    rw [PNat.add_coe,a_tag] at hg
    have hq : (powTwo j).val = 2^j := rfl
    simp only [hq,PNat.val_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_one] at hg
    linarith
  · have hn : (a (tag A (powTwo j))).val+1 ≤ (a (tag A (powTwo j))).val :=
      (lower_iff _ _).mp (hl.trans he.1)
    omega

def bsc (p : ℝ) (hp : 0 < p) (hq : p < 1/2) : Chan where
  X := Fin 2
  Y := Fin 2
  W x := ⟨fun y => if x=y then 1-p else p,by
    intro y;dsimp;split <;> linarith,by
    fin_cases x <;> simp [Fin.sum_univ_two]⟩
variable {p : ℝ} (hp : 0 < p) (hq : p < 1/2)

theorem bsc_strict :
    J 1 ≤ bsc p hp hq ∧ ¬ bsc p hp hq ≤ J 1 ∧
    bsc p hp hq ≤ J 2 ∧ ¬ J 2 ≤ bsc p hp hq := by
  refine ⟨(lower_iff _ _).mpr (a _).pos,?_,
    of_maps _ _ _ (table_realizes _) (fun f _ => (card_le_univ _).trans (by change Fintype.card (Fin 2) ≤ 2; decide)),?_⟩
  · intro h
    obtain ⟨q,hq'⟩ := blind_constant (A:=bsc p hp hq) _ h
    have he := (hq' (0:Fin 2) (0:Fin 2)).trans (hq' (1:Fin 2) (0:Fin 2)).symm
    simp [bsc] at he
    linarith
  · intro h
    have he : (best (bsc p hp hq)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      apply best_sep _ x hx y hy (0:Fin 2) <;>
        simp only [bsc] <;> split <;> linarith
    have hh : 2 ≤ (best (bsc p hp hq)).card := (lower_iff _ _).mp h
    omega

def gapClass (A : Chan) := insert A (Set.range J)
def gapValue (A : Chan) := if A ≤ J 1 then (0:ℝ) else if J 2 ≤ A then bits (a A).val else 1/2

theorem gap_ref (m : ℕ+) : gapValue (J m) = bits m.val := by
  rw [gapValue,J_ord,J_ord,a_ref]
  by_cases h : m ≤ 1
  · have he : m = 1 := h.antisymm m.pos
    simp [he,bits]
  · have he : (2:ℕ+) ≤ m := lt_of_not_ge h
    simp [h,he]

theorem gap_compare (m : ℕ+) :
    (bits m.val ≤ 1/2 ↔ m ≤ 1) ∧ (1/2 ≤ bits m.val ↔ 2 ≤ m) := by
  by_cases h : m ≤ 1
  · have he : m = 1 := h.antisymm m.pos
    norm_num [he,bits]
  · have he : (2:ℕ+) ≤ m := lt_of_not_ge h
    have hb := bits_le.mpr he
    have hg : bits ((2:ℕ+).val) = 1 := by simpa [powTwo] using powTwo_bits 1
    rw [hg] at hb
    simp only [h,he,iff_false,iff_true]
    constructor <;> linarith

theorem bsc_counterexample :
    CalComplete (S:=gapClass (bsc p hp hq)) (fun m => Set.mem_insert_of_mem _ ⟨m,rfl⟩)
      (fun x => gapValue x.val) ∧ gapValue (bsc p hp hq) = 1/2 ∧
    ∀ n, ¬ equiv (bsc p hp hq) (J n) := by
  let W := bsc p hp hq
  obtain ⟨h1,h2,h3,h4⟩ := bsc_strict hp hq
  have hv : gapValue W = 1/2 := by rw [gapValue,if_neg h2,if_neg h4]
  have hl (m : ℕ+) : J m ≤ W ↔ m ≤ 1 := by
    refine ⟨fun h => ?_,fun h => ((J_ord _ _).mpr h).trans h1⟩
    by_contra! he
    exact h4 (((J_ord _ _).mpr (show (2:ℕ+) ≤ m from he)).trans h)
  have hu (m : ℕ+) : W ≤ J m ↔ 2 ≤ m := by
    refine ⟨fun h => ?_,fun h => h3.trans ((J_ord _ _).mpr h)⟩
    by_contra! he
    exact h2 (h.trans ((J_ord _ _).mpr (show m ≤ (1:ℕ+) from Nat.le_of_lt_succ (show m.val < 2 from he))))
  refine ⟨⟨?_,gap_ref⟩,hv,?_⟩
  · rintro ⟨A,hA⟩ ⟨B,hB⟩
    change A ≤ B ↔ gapValue A ≤ gapValue B
    rcases hA with rfl|⟨a,rfl⟩ <;> rcases hB with rfl|⟨b,rfl⟩
    · simp
    · rw [show bsc p hp hq = W by rfl,hv,gap_ref,hu,(gap_compare _).2]
    · rw [show bsc p hp hq = W by rfl,hv,gap_ref,hl,(gap_compare _).1]
    · rw [gap_ref,gap_ref,J_ord,bits_le]
  · intro n h
    exact not_le_of_gt (by decide : (1:ℕ+) < 2) (((hu _).mp h.1).trans ((hl _).mp h.2))
end Info.Scale
