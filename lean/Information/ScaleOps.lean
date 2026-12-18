import Information.ScaleSupp
import Information.Unrestricted

/-! Composition of decision values, operations.tex:39–50. -/
noncomputable section
open Finset Sum
open scoped Classical
namespace Info.Scale
variable {X U : Type} [Fintype X] [Fintype U] [Nonempty U]

def times (A B : Chan) : Chan where
  X := A.X × B.X
  Y := A.Y × B.Y
  W x := (A.W x.1).prod (B.W x.2)

def value (A : Chan) (F : X → U → ℝ) := H A.W F

def gain (A : Chan) (F : X → U → ℝ) (e : X → A.X) (d : A.Y → U) :=
  ∑ x, avg (A.W (e x)) (F x ∘ d)

theorem gain_eq (A : Chan) (F : X → U → ℝ) (e : X → A.X) (d : A.Y → U) :
    gain A F e d = dot F (play A.W (e,d)) := by
  unfold play
  rw [dot_map]
  simp only [gain,avg,Function.comp_apply,dot,mul_comm]

theorem gain_le (A : Chan) (F : X → U → ℝ) (e : X → A.X) (d : A.Y → U) :
    gain A F e d ≤ value A F := by
  rw [gain_eq]
  exact le_peak (fun r : Rule A.X A.Y X U => dot F (play A.W r)) (e,d)

theorem achieve (A : Chan) (F : X → U → ℝ) :
    ∃ e d, value A F = gain A F e d := by
  obtain ⟨⟨e,d⟩,he⟩ := at_peak (fun u : Rule A.X A.Y X U => dot F (play A.W u))
  exact ⟨e,d,he.trans (gain_eq _ _ _ _).symm⟩

/-- The omitted states are assigned zero payoff, leaving weights unchanged.
    In particular the empty restriction is well-defined. -/
def rest (F : X → U → ℝ) (s : Finset X) (x : X) (u : U) := if x ∈ s then F x u else 0

theorem combine_gain (A B : Chan) (F : X → U → ℝ) (s : Finset X)
    (e : X → A.X) (d : A.Y → U) (f : X → B.X) (g : B.Y → U) :
    gain (plus A B) F (fun x => if x ∈ s then inl (e x) else inr (f x)) (Sum.elim d g) =
      gain A (rest F s) e d + gain B (rest F sᶜ) f g := by
  unfold gain
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  dsimp only
  by_cases hx : x ∈ s
  · rw [if_pos hx,left_eval]
    simp [rest,hx,avg,Function.comp]
  · rw [if_neg hx,right_eval]
    simp [rest,hx,avg,Function.comp]

theorem plus_value (A B : Chan) (F : X → U → ℝ) :
    value (plus A B) F = peak (fun s : Finset X =>
      value A (rest F s) + value B (rest F sᶜ)) := by
  apply le_antisymm
  · obtain ⟨e,d,he⟩ := achieve (plus A B) F
    let s := univ.filter (fun x => (e x).isLeft)
    let a := Sum.elim id (fun _ : B.X => Classical.choice A.nx) ∘ e
    let b := Sum.elim (fun _ : A.X => Classical.choice B.nx) id ∘ e
    have ha : e = fun x => if x ∈ s then inl (a x) else inr (b x) := by
      funext x
      change X → A.X ⊕ B.X at e
      simp only [s,mem_filter,mem_univ,true_and,a,b,Function.comp_apply]
      cases e x <;> simp
    have hd : d = Sum.elim (d ∘ inl) (d ∘ inr) := by
      funext y
      change A.Y ⊕ B.Y at y
      cases y <;> rfl
    rw [he,ha,hd,combine_gain]
    exact (add_le_add (gain_le _ _ _ _) (gain_le _ _ _ _)).trans (le_peak (fun s : Finset X => value A (rest F s) + value B (rest F sᶜ)) s)
  · apply peak_le
    intro s
    obtain ⟨e,d,he⟩ := achieve A (rest F s)
    obtain ⟨f,g,hf⟩ := achieve B (rest F sᶜ)
    rw [he,hf,← combine_gain]
    exact gain_le _ _ _ _

def response (B : Chan) (F : X → U → ℝ) (f : X → B.X) (x : X) (h : B.Y → U) :=
  avg (B.W (f x)) (F x ∘ h)

theorem times_eval (A B : Chan) (x : A.X) (z : B.X) (g : (times A B).Y → ℝ) :
    avg ((times A B).W (x,z)) g = avg (A.W x) (fun y => avg (B.W z) (fun u => g (y,u))) :=
  avg_prod _ _ _

omit [Fintype U] [Nonempty U] in
theorem times_gain (A B : Chan) (F : X → U → ℝ) (e : X → A.X) (f : X → B.X)
    (d : A.Y → B.Y → U) :
    gain (times A B) F (fun x => (e x,f x)) (Function.uncurry d) =
      gain A (response B F f) e d := by
  apply sum_congr rfl
  intro x _
  exact times_eval _ _ _ _ _

theorem times_value (A B : Chan) (F : X → U → ℝ) :
    value (times A B) F = peak (fun f : X → B.X => value A (response B F f)) := by
  apply le_antisymm
  · obtain ⟨e,d,h⟩ := achieve (times A B) F
    rw [h]
    have he := times_gain A B F (Prod.fst ∘ e) (Prod.snd ∘ e) (Function.curry d)
    exact he.le.trans ((gain_le _ _ _ _).trans (le_peak (fun f => value A (response B F f)) (Prod.snd ∘ e)))
  · apply peak_le
    intro f
    obtain ⟨e,d,h⟩ := achieve A (response B F f)
    rw [h,← times_gain]
    exact gain_le _ _ _ _

theorem times_swap (A B : Chan) : times A B ≤ times B A := by
  apply recode Prod.swap Prod.swap
  rintro ⟨x,y⟩ g
  rw [times_eval,times_eval]
  simp only [avg,mul_sum,Function.comp_apply,Prod.swap_prod_mk]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem value_mono {A B : Chan} (h : A ≤ B) (F : X → U → ℝ) :
    value A F ≤ value B F := by
  obtain ⟨C,hC,he⟩ := H_attain A.W F
  exact he.le.trans (through _ (sim_trans h hC))

theorem value_equiv {A B : Chan} (h : equiv A B) (F : X → U → ℝ) :
    value A F = value B F := le_antisymm (value_mono h.1 F) (value_mono h.2 F)

theorem times_comm (A B : Chan) : equiv (times A B) (times B A) :=
  ⟨times_swap A B,times_swap B A⟩

theorem compose_values (A B : Chan) (F : X → U → ℝ) :
    value (plus A B) F = peak (fun s : Finset X =>
      value A (rest F s) + value B (rest F sᶜ)) ∧
    value (times A B) F = peak (fun f : X → B.X => value A (response B F f)) ∧
    value (times A B) F = peak (fun e : X → A.X => value B (response A F e)) :=
  ⟨plus_value _ _ _,times_value _ _ _,(value_equiv (times_comm A B) F).trans (times_value _ _ _)⟩

omit [Fintype X] [Fintype U] [Nonempty U] in
theorem response_nonneg (B : Chan) (F : X → U → ℝ)
    (hf : ∀ x u, 0 ≤ F x u) (f : X → B.X) : ∀ x h, 0 ≤ response B F f x h :=
  fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Law.nonneg _ _) (hf _ _)

theorem response_N (B : Chan) (F : X → U → ℝ) (f : X → B.X) :
    N (response B F f) = N F := by
  apply sum_congr rfl
  intro x _
  apply le_antisymm
  · apply peak_le
    intro h
    exact (B.W (f x)).avg_le _ (fun y => le_peak (F x) (h y))
  · obtain ⟨u,hu⟩ := at_peak (F x)
    exact hu.le.trans ((avg_const (B.W (f x)) _).ge.trans
      (le_peak (response B F f x) (fun _ => u)))

theorem rest_N (F : X → U → ℝ) (s : Finset X) :
    N (rest F s) + N (rest F sᶜ) = N F := by
  unfold N
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have hz : peak (fun _ : U => (0:ℝ)) = 0 := by
    obtain ⟨u,h⟩ := at_peak (fun _ : U => (0:ℝ))
    exact h
  unfold rest
  by_cases h : x ∈ s <;> simp [h,hz]

end Info.Scale
