import Information.RankDeadline
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {I Ω X Y Z : Type} [Fintype I] [Fintype Ω] {N : ℕ}

lemma list_capacity (s : I ≃ Fin (Fintype.card I)) (k : ℕ) (hk : k < Fintype.card I) :
    (univ.filter (fun i => (s i).val < k)).card = k := by
  rw [show univ.filter (fun i => (s i).val < k) = (Iio (⟨k,hk⟩ : Fin (Fintype.card I))).map
      s.symm.toEmbedding by
    ext i
    simp only [mem_filter,mem_univ,true_and,Finset.mem_map,mem_Iio,Equiv.toEmbedding_apply,
      Equiv.symm_apply_eq]
    simp [Fin.lt_def]]
  rw [card_map,Fin.card_Iio]

lemma list_optimal (p : Law I) (s : Sorted p.mass) (k : ℕ) (A : I → Prop)
    [DecidablePred A] (hk : (univ.filter A).card ≤ k) :
    p.mean (fun i => if A i then 1 else 0) ≤ p.mean (fun i => hit (s.ord i).val k) := by
  by_cases h : k < Fintype.card I
  · let c := s.ord.symm ⟨k,h⟩
    have hu (i : I) : p i * (if A i then 1 else 0) - p c * (if A i then 1 else 0) ≤
        p i * hit (s.ord i).val k - p c * hit (s.ord i).val k := by
      have hc : (s.ord c).val = k := by simp [c]
      unfold hit
      by_cases hi : (s.ord i).val < k
      · have h' : p c ≤ p i := s.sorted (show (s.ord i).val ≤ (s.ord c).val by omega)
        rw [if_pos hi]
        split <;> simp [h']
      have h' : p i ≤ p c := s.sorted (show (s.ord c).val ≤ (s.ord i).val by omega)
      rw [if_neg hi]
      split <;> simp [h']
    have hsum := sum_le_sum (s:=univ) (fun i _ => hu i)
    simp only [sum_sub_distrib] at hsum
    have ht : (∑ i, p c * (if A i then 1 else 0)) ≤ ∑ i, p c * hit (s.ord i).val k := by
      simp only [hit,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one,list_capacity s.ord k h]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (p.pos c).le
    unfold Law.mean
    linarith
  exact p.mean_mono fun i => by
    have hi := lt_of_lt_of_le (s.ord i).isLt (le_of_not_gt h)
    simp only [hit,if_pos hi]
    split <;> norm_num

variable {p : Law Ω} {x : Ω → X} {w : Ω → Y} {v : Ω → Z}

def simulated (t : Orders p x v N) (z : Values v) (k : ℕ) (i : X) (j : Fin N) :=
  ∃ r : Row x v z, r.val = i ∧ ((t z).ord (r,j)).val < k

lemma simulation_count (t : Orders p x v N) (y : Values w) (z : Values v) (k : ℕ) :
    (univ.filter (fun i : Row x w y × Fin N => simulated t z k i.1.val i.2)).card ≤ k := by
  let A := univ.filter (fun i : Row x w y × Fin N => simulated t z k i.1.val i.2)
  choose r hr hk using fun a : A => (mem_filter.mp a.2).2
  let f : A → Fin k := fun a => ⟨((t z).ord (r a,a.1.2)).val,hk a⟩
  have hf : Function.Injective f := by
    intro a b he
    have he' : (r a,a.1.2) = (r b,b.1.2) := (t z).ord.injective (Fin.ext (congrArg (fun i : Fin k => i.val) he))
    obtain ⟨h1,h2⟩ := Prod.mk.inj he'
    exact Subtype.ext (Prod.ext (Subtype.ext ((hr a).symm.trans ((congrArg Subtype.val h1).trans (hr b)))) h2)
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf

lemma simulated_actual (t : Orders p x v N) (k : ℕ) (u : Ω) (j : Fin N) :
    (if simulated t (tag x v u).1 k (x u) j then (1:ℝ) else 0) = test t k (u,j) := by
  have he : simulated t (tag x v u).1 k (x u) j ↔ place t (u,j) < k := by
    refine ⟨?_,fun h => ⟨(tag x v u).2,rfl,h⟩⟩
    rintro ⟨r,hr,hk⟩
    rwa [show r = (tag x v u).2 from Subtype.ext hr] at hk
  simp only [he,test,hit]

lemma simulation_bound (hn : 0 < N) (s : Orders p x w N) (t : Orders p x v N)
    (y : Values w) (z : Values v) (k : ℕ) :
    ((post p x w y).pair (aux hn)).mean
      (fun a => if simulated t z k a.1.val a.2 then 1 else 0) ≤
    ((post p x w y).pair (aux hn)).mean (fun a => hit ((s y).ord a).val k) := by
  let S : Sorted ((post p x w y).pair (aux hn)).mass :=
    ⟨(s y).ord,fun h => (priority_iff _ hn _ _).mp ((s y).sorted h)⟩
  exact list_optimal _ S _ _ (simulation_count t y z k)

end Info.Rank
