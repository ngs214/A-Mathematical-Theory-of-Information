import Information.RankRetain
import Information.RankAtoms

/-! Bayes' formula on the actual support of a joint law. -/
noncomputable section
namespace Info.Rank
open Finset Real Filter
open scoped Classical Topology
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable (p : Info.Law X) (K : Channel X Y) (J : Channel X Z) (f : Z → Y)

def raw : Info.Law (X × Z) := Tables.linked p J
abbrev Path := {a // 0 < (raw p J).p a}
def state (a : Path p J) := a.val.1
def lastObs (a : Path p J) := a.val.2
def jointLaw := restrictLaw (raw p J)

lemma path_pi (u : Path p J) : 0 < p.p (state p J u) :=
  pos_of_mul_pos_left u.property ((J _).nonneg _)

lemma path_prob (u : Path p J) : 0 < (J (state p J u)).p (lastObs p J u) :=
  pos_of_mul_pos_right u.property (p.nonneg _)

lemma path_expect (g : X → Z → ℝ) :
    (jointLaw p J).mean (fun u => g (state p J u) (lastObs p J u)) =
      ∑ i, p.p i * ∑ z, (J i).p z * g i z := by
  have h := support_sum (raw p J) (fun u => g u.1 u.2)
  rw [Fintype.sum_prod_type] at h
  simpa only [jointLaw,restrictLaw,Law.mean,raw,Tables.linked,mul_sum,mul_assoc,state,lastObs] using h

lemma path_atom (hf : projects K J f) (u : Path p J) :
    atom (jointLaw p J) (f ∘ lastObs p J) u = (reference p K).p (f (lastObs p J u)) := by
  unfold projects at hf
  have he := path_expect p J (fun _ z => if f z = f (lastObs p J u) then 1 else 0)
  simpa only [Law.mean,mul_ite,mul_one,mul_zero,Function.comp_apply,atom,
    reference,Tables.mass,hf] using he

lemma path_joint_atom (hf : projects K J f) (u : Path p J) :
    atom (jointLaw p J) (fun a => (state p J a, f (lastObs p J a))) u =
      p.p (state p J u) * (K (state p J u)).p (f (lastObs p J u)) := by
  let g := fun i z => if i = state p J u then
    (if f z = f (lastObs p J u) then (1:ℝ) else 0) else 0
  have he := path_expect p J g
  simp only [g,mul_ite,mul_one,mul_zero,← ite_sum_zero,sum_ite_eq',mem_univ,if_true] at he
  rw [hf]
  apply Eq.trans _ he
  refine sum_congr rfl fun v _ => ?_
  simp only [Prod.mk.injEq]
  by_cases h : state p J v = state p J u <;> simp [h,mul_ite]

lemma path_posterior (hf : projects K J f) (u : Path p J) :
    prob (jointLaw p J) (state p J) (f ∘ lastObs p J) u =
      p.p (state p J u) * (K (state p J u)).p (f (lastObs p J u)) /
       (reference p K).p (f (lastObs p J u)) := by
  rw [prob_eq,path_atom _ _ _ _ hf]
  exact congrArg (· / _) (path_joint_atom p K J f hf u)

lemma path_density (hf : projects K J f) (u : Path p J) :
    density (jointLaw p J) (state p J) (f ∘ lastObs p J) (state p J) (lastObs p J) u =
    logb 2 (condRatio p K J f (state p J u) (lastObs p J u)) := by
  have hid : projects J J id := fun i y => by simp
  rw [density,path_posterior p K J f hf]
  have hj := path_posterior p J J id hid u
  simp only [Function.id_comp,id_eq] at hj
  rw [hj,condRatio]
  have ha := path_pi p J u
  have hb := path_prob p J u
  have hc := hb.trans_le (projection_le K J f hf _ _)
  have hd := reference_pos p J ha hb.ne'
  have he := reference_pos p K ha hc.ne'
  congr 1
  field_simp
  ring

end Info.Rank
