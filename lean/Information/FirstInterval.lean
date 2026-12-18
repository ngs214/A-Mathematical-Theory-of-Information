import Information.First
import Information.BlockOrbit
noncomputable section
open Filter Topology Finset
open scoped Classical
namespace Info.Block
open Scale

def channel (n : ℕ) : Chan := ⟨X n,Y n,W n⟩

theorem disjoint (n : ℕ) : 2^n ≤ (a (channel n)).val := by
  let e : (Fin n → Fin 2) → X n := fun b i => splitPair (b i)
  have hread : ∀ b y, y ∈ (splitPair b).val → whichHalf y = b := by decide
  have hinj : Function.Injective e := by
    intro b c he
    funext i
    exact (show Function.Injective splitPair from by
      unfold Function.Injective; decide) (congrFun he i)
  letI : DecidableEq (X n) := Classical.typeDecidableEq _
  letI : DecidableEq (channel n).X := Classical.typeDecidableEq _
  have hs : Sep (channel n) (univ.image e) := by
    intro x hx x' hx' y hy hy'
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    obtain ⟨c,_,rfl⟩ := mem_image.mp hx'
    have hc := (W_support (e b) y).mp hy
    have hd := (W_support (e c) y).mp hy'
    exact congrArg e (funext fun i => (hread _ _ (hc i)).symm.trans (hread _ _ (hd i)))
  have h := best_ge hs
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin] at h
  exact h

theorem block_error (n : ℕ) (m : ℕ+) : err (J m) (channel n) = 1 - S n m.val :=
  simulation n m.val m.pos

def links (M : ℕ → ℕ+) (n : ℕ) := J (M n)

theorem equivalent (h : ℕ → ℕ) (hd : Tendsto h atTop atTop)
    (hs : Tendsto (fun n => (h n : ℝ) / n) atTop (𝓝 0))
    (M : ℕ → ℕ+) (hb : ∀ n, 2^n ≤ (M n).val * 2^(h n) ∧ (M n).val ≤ 2^(n+h n)) :
    FirstEquiv (links M) (ref 1) ∧ FirstEquiv (links M) channel := by
  have hf : First channel (links M) := by
    apply perfect h hs
    intro n
    apply tag_capacity
    apply le_trans (hb n).2
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (disjoint n)
  have hg : First (links M) channel := by
    have h2 : Tendsto (fun n => ((h n + h n : ℕ) : ℝ)/n) atTop (𝓝 0) := by
      simpa only [Nat.cast_add,add_div,zero_add] using hs.add hs
    refine ⟨_,allow h2,?_⟩
    have hu := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp hd)
    refine squeeze_zero (fun n => err_nn _ _) (fun n => ?_) hu
    have hl : J (powTwo (n+h n)) ≤ tag (links M n) (powTwo (h n+h n)) := by
      apply label_capacity
      change 2^(n+h n) ≤ 2^(h n+h n) * (M n).val
      rw [pow_add,pow_add,mul_comm _ (M n).val,← mul_assoc]
      exact Nat.mul_le_mul_right _ (hb n).1
    apply (err_anti hl _).trans
    rw [block_error]
    exact high n (h n)
  refine ⟨⟨perfect h hs ?_,perfect h hs ?_⟩,hg,hf⟩
  · intro n
    rw [ref_one]
    apply label_capacity
    rw [mul_comm]
    exact (hb n).1
  · intro n
    rw [ref_one]
    apply label_capacity
    change (M n).val ≤ 2^(h n)*2^n
    rw [mul_comm,← pow_add]
    exact (hb n).2

theorem interval_and_rate (h : ℕ → ℕ) (hd : Tendsto h atTop atTop)
    (hs : Tendsto (fun n => (h n : ℝ)/n) atTop (𝓝 0))
    (α : ℝ) (ha : α ∈ Set.Icc (0:ℝ) 1) :
    ∃ M : ℕ → ℕ+, (∀ n, 2^n ≤ (M n).val * 2^(h n) ∧ (M n).val ≤ 2^(n+h n)) ∧
      Tendsto (fun n => S n (M n).val) atTop (𝓝 α) ∧
      FirstEquiv (links M) (ref 1) ∧ FirstEquiv (links M) channel ∧
      ∀ g : SeriesChan → ℝ, (∀ A B, First A B → g B ≤ g A) →
        g (ref 1) = 1 → g (links M) = 1 ∧ g channel = 1 := by
  obtain ⟨m,hb,ht⟩ := attainable_interval h hd hs α ha
  let M (n : ℕ) : ℕ+ := ⟨m n,(hb n).1⟩
  obtain ⟨he,hc⟩ := equivalent h hd hs M (fun n => (hb n).2)
  refine ⟨M,fun n => (hb n).2,ht,he,hc,fun g hg h1 => ?_⟩
  have hl := (le_antisymm (hg _ _ he.2) (hg _ _ he.1)).trans h1
  exact ⟨hl,(le_antisymm (hg _ _ hc.1) (hg _ _ hc.2)).trans hl⟩
end Info.Block
