import Information.TablesGeometry

noncomputable section
open Finset
open scoped Classical
namespace Info.Scale

variable {J : Type} [Fintype J]

def distanceSq (s v : J → ℝ) := ∑ j, (s j - v j)^2

theorem projection_inner {C : Set (J → ℝ)} (hc : Convex ℝ C) (s : J → ℝ)
    {v : J → ℝ} (hv : v ∈ C) (hm : ∀ u ∈ C, distanceSq s v ≤ distanceSq s u)
    {u : J → ℝ} (hu : u ∈ C) : ∑ j, (s j - v j)*(u j - v j) ≤ 0 := by
  let a := ∑ j, (s j-v j)*(u j-v j)
  let b := distanceSq u v
  by_contra! ha
  change 0 < a at ha
  have hb : 0 ≤ b := sum_nonneg fun _ _ => sq_nonneg _
  let t := min 1 (a/(b+1))
  have ht : 0 < t := lt_min one_pos (by positivity)
  have ht' : t ≤ 1 := min_le_left _ _
  have h : t*(b+1) ≤ a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have he := hm _ (hc hv hu (sub_nonneg.mpr ht') ht.le (sub_add_cancel _ _))
  have hk : distanceSq s ((1-t) • v + t • u) = distanceSq s v - 2*t*a + t^2*b := by
    unfold a b distanceSq
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  rw [hk] at he
  have h' : t*b < 2*a := by linarith
  linarith [mul_lt_mul_of_pos_left h' ht]

theorem projection_le {C : Set (J → ℝ)}
    (hd : ∀ v u, v ∈ C → 0 ≤ u → u ≤ v → u ∈ C)
    {s v : J → ℝ} (hs : 0 ≤ s) (hv : v ∈ C) (hn : 0 ≤ v)
    (hi : ∀ u ∈ C, ∑ j, (s j-v j)*(u j-v j) ≤ 0) : v ≤ s := by
  have hu := hd v (fun j => min (s j) (v j)) hv
    (fun j => le_min (hs j) (hn j)) (fun j => min_le_right _ _)
  intro k
  by_contra! h
  have he : 0 < ∑ j, (s j-v j)*(min (s j) (v j)-v j) := by
    refine sum_pos' (fun j _ => ?_) ⟨k,mem_univ _,?_⟩
    · rcases le_total (s j) (v j) with a|a
      · rw [min_eq_left a]; exact mul_self_nonneg _
      rw [min_eq_right a,sub_self,mul_zero]
    rw [min_eq_left h.le]
    exact mul_self_pos.mpr (sub_ne_zero.mpr h.ne)
  exact (not_le.mpr he) (hi _ hu)

variable {I Y X : Type} [Fintype I] [Fintype Y] [Fintype X] [Nonempty I] [Nonempty J]
    {U : J → Type} [∀ j, Fintype (U j)] [∀ j, Nonempty (U j)]

theorem nearest_separator (W : Channel I Y) (p : Law X) (f : ∀ j, X → U j → ℝ)
    (hf : ∀ j x u, f j x u ∈ Set.Icc (0:ℝ) 1)
    (s : J → ℝ) (hs : 0 ≤ s) (bad : s ∉ guarantees W p f) :
    ∃ v ∈ guarantees W p f, (∀ u ∈ guarantees W p f, distanceSq s v ≤ distanceSq s u) ∧
      v ≤ s ∧ (∀ u ∈ guarantees W p f, ∑ j, (s j-v j)*(u j-v j) ≤ 0) ∧
      ∃ q : Law J, (∀ j, q.p j = (s j-v j)/(∑ i, (s i-v i))) ∧
        H W (weighted p f q) < ∑ j, q.p j * s j := by
  obtain ⟨ne,hc,hv,hd⟩ := guarantee_geometry W p f hf
  have hcont : Continuous (distanceSq s) := by
    unfold distanceSq
    exact continuous_finset_sum _ fun j _ => (continuous_const.sub (continuous_apply j)).pow _
  obtain ⟨v,mem,hm⟩ := hc.exists_isMinOn ne hcont.continuousOn
  have hmin : ∀ u ∈ guarantees W p f, distanceSq s v ≤ distanceSq s u := fun _ hu => hm hu
  have hi := fun u (hu : u ∈ guarantees W p f) => projection_inner hv s mem hmin hu
  have vl := projection_le (fun _ _ h => hd h) hs mem mem.1 hi
  refine ⟨v,mem,hmin,vl,hi,?_⟩
  have hh : ∃ k, v k < s k := by
    by_contra! e
    exact bad (le_antisymm vl e ▸ mem)
  obtain ⟨k,hk⟩ := hh
  let c := ∑ i, (s i-v i)
  have cp : 0 < c := sum_pos' (fun i _ => sub_nonneg.mpr (vl i))
    ⟨k,mem_univ _,sub_pos.mpr hk⟩
  let q : Law J := ⟨fun j => (s j-v j) / c,fun j => div_nonneg (sub_nonneg.mpr (vl j)) cp.le,
    by rw [← sum_div]; exact div_self cp.ne'⟩
  refine ⟨q,fun _ => rfl,?_⟩
  obtain ⟨D,hD,he⟩ := (max_weighted W p f q).1
  let u := fun j => dot (component p f j) D
  have hu : u ∈ guarantees W p f :=
    ⟨fun j => sum_nonneg fun x _ => sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (p.nonneg x) (hf j x _).1) ((D x).nonneg a), D,hD,fun _ => le_rfl⟩
  have hp : 0 < ∑ j, (s j-v j)*(s j-v j) :=
    sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨k,mem_univ _,mul_self_pos.mpr (sub_ne_zero.mpr hk.ne')⟩
  have e := (hi u hu).trans_lt hp
  simp only [mul_sub,sum_sub_distrib] at e
  rw [he]
  change ∑ j, (s j-v j) / c * u j < ∑ j, (s j-v j) / c * s j
  simp only [div_mul_eq_mul_div,← sum_div]
  exact div_lt_div_of_pos_right (sub_lt_sub_iff_right _ |>.mp e) cp

end Info.Scale
