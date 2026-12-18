import Information.Rank

/-! Disintegration of a finite joint law on its support. Only realized values are indexed.
    This allows each posterior to have a different support, without assigning ranks at zero. -/
noncomputable section
namespace Info.Rank
open Finset Real
open scoped Classical

variable {Ω A B Y : Type} [Fintype Ω] {N : ℕ}

def Law.mean (p : Law Ω) (f : Ω → ℝ) := ∑ u, p u * f u

lemma Law.mean_mono (p : Law Ω) {f g : Ω → ℝ} (h : ∀ u, f u ≤ g u) :
    p.mean f ≤ p.mean g := sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (p.pos u).le

lemma Law.mean_const (p : Law Ω) (c : ℝ) : p.mean (fun _ => c) = c := by
  rw [mean, ← sum_mul, p.total, one_mul]

lemma Law.mean_sub (p : Law Ω) (f g : Ω → ℝ) :
    p.mean (fun u => f u - g u) = p.mean f - p.mean g := by
  simp [mean, mul_sub, sum_sub_distrib]

lemma Law.mean_add (p : Law Ω) (f g : Ω → ℝ) :
    p.mean (fun u => f u + g u) = p.mean f + p.mean g := by
  simp [mean, mul_add, sum_add_distrib]

lemma Law.mean_smul (p : Law Ω) (c : ℝ) (f : Ω → ℝ) :
    p.mean (fun u => c * f u) = c * p.mean f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma Law.mean_nonneg (p : Law Ω) {f : Ω → ℝ} (h : ∀ u, 0 ≤ f u) :
    0 ≤ p.mean f := (p.mean_const 0).symm.le.trans (p.mean_mono h)

def Law.pair [Fintype A] (p : Law Ω) (q : Law A) : Law (Ω × A) where
  mass z := p z.1 * q z.2
  pos _ := mul_pos (p.pos _) (q.pos _)
  total := by rw [Fintype.sum_prod_type]; simp [← mul_sum, q.total, p.total]

lemma Law.pair_mean [Fintype A] (p : Law Ω) (q : Law A) (f : Ω × A → ℝ) :
    (p.pair q).mean f = p.mean fun u => q.mean fun a => f (u,a) := by
  simp [mean, pair, Fintype.sum_prod_type, mul_sum, mul_assoc]

def Law.push [Fintype A] (p : Law Ω) (f : Ω → A) (hf : Function.Surjective f) : Law A where
  mass a := ∑ u, if f u = a then p u else 0
  pos a := by
    obtain ⟨u,rfl⟩ := hf a
    refine sum_pos' (fun i _ => ?_) ⟨u, mem_univ _, ?_⟩
    · split <;> simp [(p.pos _).le]
    · simp [p.pos]
  total := by rw [sum_comm]; simp [p.total]

lemma Law.push_mean [Fintype A] (p : Law Ω) (f : Ω → A) (hf : Function.Surjective f)
    (g : A → ℝ) : (p.push f hf).mean g = p.mean (fun u => g (f u)) := by
  simp only [mean, push, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

variable (p : Law Ω) (X : Ω → A) (W : Ω → Y)
abbrev Values (W : Ω → Y) := ↥(Set.range W)
abbrev Row (X : Ω → A) (W : Ω → Y) (y : Values W) :=
  ↥(Set.range (fun u : {u // W u = y.1} => X u.1))

def tag (u : Ω) : Σ y : Values W, Row X W y :=
  ⟨⟨W u, u, rfl⟩, ⟨X u, ⟨u,rfl⟩, rfl⟩⟩

omit [Fintype Ω] in
lemma tag_onto : Function.Surjective (tag X W) := by
  rintro ⟨⟨y,hy⟩,⟨a,⟨⟨u,he⟩,rfl⟩⟩⟩
  change W u = y at he
  subst y
  exact ⟨u,rfl⟩

def joint : Law (Σ y : Values W, Row X W y) := p.push (tag X W) (tag_onto X W)

def obs : Law (Values W) where
  mass y := ∑ i : Row X W y, joint p X W ⟨y,i⟩
  pos := by
    rintro ⟨y,⟨u,rfl⟩⟩
    exact sum_pos (fun i _ => (joint p X W).pos _)
      ⟨(tag X W u).2, mem_univ _⟩
  total := by rw [← Fintype.sum_sigma]; exact (joint p X W).total

def post (y : Values W) : Law (Row X W y) where
  mass i := joint p X W ⟨y,i⟩ / obs p X W y
  pos i := div_pos ((joint p X W).pos _) ((obs p X W).pos y)
  total := by rw [← sum_div]; exact div_self ((obs p X W).pos y).ne'

lemma disintegrate (f : ∀ y : Values W, Row X W y → ℝ) :
    p.mean (fun u => f (tag X W u).1 (tag X W u).2) =
    (obs p X W).mean fun y => (post p X W y).mean (f y) := by
  rw [← p.push_mean (tag X W) (tag_onto X W) (fun t => f t.1 t.2)]
  change (joint p X W).mean _ = _
  rw [Law.mean, Fintype.sum_sigma, Law.mean]
  refine sum_congr rfl fun y _ => ?_
  rw [Law.mean, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [post, ← mul_assoc, mul_div_cancel₀ _ ((obs p X W).pos y).ne']

lemma row_size (y : Values W) :
    Fintype.card (Row X W y) ≤ Fintype.card (Values X) := by
  let f : Row X W y → Values X := fun i => ⟨i.1, by
    obtain ⟨u,e⟩ := i.2
    exact ⟨u.1,e⟩⟩
  exact Fintype.card_le_of_injective f fun _ _ e =>
    Subtype.ext (congrArg (fun i : Values X => i.1) e)

end Info.Rank
