import Information.RankDensity
import Information.Basic

/-! Bridge from arbitrary finite samples, including null outcomes. Conditional
    atom identities used in the chain rule. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {Ω A B Y Z : Type} [Fintype Ω] {N d : ℕ}

lemma support_sum (p : Info.Law Ω) (f : Ω → ℝ) :
    (∑ u : {u // 0 < p.p u}, p.p u.1 * f u.1) = ∑ u, p.p u * f u := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun u => 0 < p.p u) (fun u => p.p u * f u)]
  refine (add_zero _).symm.trans ?_
  congr 1
  exact (sum_eq_zero fun u _ => by
    rw [le_antisymm (le_of_not_gt u.2) (p.nonneg _), zero_mul]).symm

def restrictLaw (p : Info.Law Ω) : Law {u // 0 < p.p u} where
  mass u := p.p u.1
  pos u := u.2
  total := by simpa [p.total] using support_sum p (fun _ => 1)

variable (p : Law Ω) (X : Ω → A) (W : Ω → Y)

def atom (W : Ω → Y) (u : Ω) := ∑ v, if W v = W u then p v else 0

lemma atom_pos (u : Ω) : 0 < atom p W u := by
  refine sum_pos' (fun v _ => ?_) ⟨u, mem_univ _, ?_⟩
  · split <;> simp [(p.pos _).le]
  · simp [p.pos]

lemma obs_eq (u : Ω) : obs p X W (tag X W u).1 = atom p W u := by
  have h := disintegrate p X W (fun y _ => if y = (tag X W u).1 then 1 else 0)
  simp only [Law.mean_const] at h
  simp only [Law.mean, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at h
  rw [← h]
  refine sum_congr rfl fun v _ => ?_
  simp [tag, Subtype.ext_iff]

omit [Fintype Ω] in
lemma tag_eq (v u : Ω) : tag X W v = tag X W u ↔ (X v, W v) = (X u, W u) := by
  constructor
  · exact fun h => congrArg (fun t : Σ y : Values W, Row X W y => (t.2.1, t.1.1)) h
  · intro e
    have inj : Function.Injective (fun t : Σ y : Values W, Row X W y => (t.2.1, t.1.1)) := by
      rintro ⟨y,i⟩ ⟨z,j⟩ hh
      have hy : y = z := Subtype.ext (congrArg Prod.snd hh)
      subst z
      have hi : i = j := Subtype.ext (congrArg Prod.fst hh)
      subst j
      rfl
    exact inj e

lemma prob_eq (u : Ω) : prob p X W u =
    atom p (fun v => (X v, W v)) u / atom p W u := by
  simp only [prob, post, obs_eq]
  congr 1
  simp only [joint, Law.push, atom, Sigma.eta, tag_eq]
  exact sum_congr rfl fun v _ => by split_ifs <;> rfl

/-- A variable making no distinctions. -/
lemma prob_const (a : A) (u : Ω) : prob p (fun _ => a) W u = 1 := by
  rw [prob_eq]
  simp [atom]
  exact div_self (atom_pos p W u).ne'

def H := p.mean (fun u => - logb 2 (prob p X W u))

lemma H_const (a : A) : H p (fun _ => a) W = 0 := by
  simp [H, prob_const, Law.mean_const]

end Info.Rank
