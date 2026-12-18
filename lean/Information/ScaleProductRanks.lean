import Information.ScaleMinStrict

/-! Independent copies, measurement.tex:607–625. The alphabets of positive
    posterior entries are indexed by the realized observation. -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Info.Scale.Copies
open Info.Rank

structure Source where
  Y : Type
  [fY : Fintype Y]
  F : Y → Type
  [fF : ∀ y, Fintype (F y)]
  P : Rank.Law Y
  A : ∀ y, Rank.Law (F y)
attribute [instance] Source.fY Source.fF

def prod (S T : Source) : Source where
  Y := S.Y × T.Y
  F y := S.F y.1 × T.F y.2
  P := S.P.pair T.P
  A y := (S.A y.1).pair (T.A y.2)

def point : Rank.Law Unit where
  mass _ := 1
  pos _ := one_pos
  total := by simp

def empty : Source where
  Y := Unit
  F _ := Unit
  P := point
  A _ := point

def copies (S : Source) : ℕ → Source
  | 0 => empty
  | n+1 => prod (copies S n) S

variable {I J : Type} [Fintype I] [Fintype J]

def powerNorm (a : Rank.Law I) (q : ℝ) := (∑ i, a i ^ q)^(1/q)
def B (S : Source) (q : ℝ) := S.P.mean fun y => powerNorm (S.A y) q
def Binf (S : Source) := S.P.mean fun y => Rank.best (S.A y)
abbrev topCost (S : Source) (r : ℝ) := Rank.U S.P S.A r
abbrev cost (S : Source) (r : ℝ) := Rank.condCost S.P S.A r

theorem norm_pair (a : Rank.Law I) (b : Rank.Law J) (q : ℝ) :
    powerNorm (a.pair b) q = powerNorm a q * powerNorm b q := by
  unfold powerNorm
  rw [Fintype.sum_prod_type,← mul_rpow
    (sum_nonneg (fun i _ => rpow_nonneg (a.pos i).le _))
    (sum_nonneg (fun j _ => rpow_nonneg (b.pos j).le _)), sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_rpow (a.pos i).le (b.pos j).le

theorem best_pair (a : Rank.Law I) (b : Rank.Law J) :
    Rank.best (a.pair b) = Rank.best a * Rank.best b := by
  apply le_antisymm _ (Rank.le_best (a.pair b) (winner a,winner b))
  exact mul_le_mul (Rank.le_best a _) (Rank.le_best b _) (b.pos _).le (a.pos _).le

theorem mean_pair (a : Rank.Law I) (b : Rank.Law J) (f : I → ℝ) (g : J → ℝ) :
    (a.pair b).mean (fun x => f x.1 * g x.2) = a.mean f * b.mean g := by
  rw [Rank.Law.pair_mean]
  simp only [Rank.Law.mean_smul]
  simp only [Rank.Law.mean,sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem entropy_pair (a : Rank.Law I) (b : Rank.Law J) :
    (a.pair b).mean (fun x => -logb 2 (a.pair b x)) =
      a.mean (fun i => -logb 2 (a i)) + b.mean (fun j => -logb 2 (b j)) := by
  rw [Rank.Law.pair_mean]
  simp only [Rank.Law.pair]
  simp_rw [fun i j => logb_mul (b:=2) (a.pos i).ne' (b.pos j).ne',neg_add,
    Rank.Law.mean_add,Rank.Law.mean_const]

theorem B_prod (S T : Source) (q : ℝ) : B (prod S T) q = B S q * B T q := by
  change (S.P.pair T.P).mean (fun y => powerNorm ((S.A y.1).pair (T.A y.2)) q) = _
  simp only [norm_pair]
  exact mean_pair S.P T.P (fun y => powerNorm (S.A y) q) (fun y => powerNorm (T.A y) q)

theorem Binf_prod (S T : Source) : Binf (prod S T) = Binf S * Binf T := by
  change (S.P.pair T.P).mean (fun y => Rank.best ((S.A y.1).pair (T.A y.2))) = _
  simp only [best_pair]
  exact mean_pair S.P T.P (fun y => Rank.best (S.A y)) (fun y => Rank.best (T.A y))

theorem B_pos (S : Source) (q : ℝ) : 0 < B S q := by
  apply Rank.Law.mean_pos
  intro y
  haveI := (S.A y).nonempty
  exact rpow_pos_of_pos (sum_pos (fun i _ => rpow_pos_of_pos ((S.A y).pos i) _) univ_nonempty) _

theorem Binf_pos (S : Source) : 0 < Binf S := S.P.mean_pos fun y => (S.A y).pos _

theorem B_V (S : Source) (r : ℝ) :
    S.P.mean (fun y => V (S.A y) r) = B S (1/(1+r)) := by
  simp [B,V,psum,powerNorm]

theorem topCost_prod (S T : Source) (r : ℝ) :
    topCost (prod S T) r = topCost S r + topCost T r := by
  simp only [topCost,all_order_sup]
  split
  · unfold arimoto
    split
    · change (S.P.pair T.P).mean (fun y =>
        ((S.A y.1).pair (T.A y.2)).mean (fun i => -logb 2 ((S.A y.1).pair (T.A y.2) i))) = _
      rw [Rank.Law.pair_mean]
      simp only [entropy_pair,Rank.Law.mean_add,Rank.Law.mean_const]
    · rw [B_V,B_V,B_V,B_prod,logb_mul (B_pos _ _).ne' (B_pos _ _).ne',add_div]
  · change -logb 2 (Binf (prod S T)) / |r| = -logb 2 (Binf S) / |r| + -logb 2 (Binf T) / |r|
    rw [Binf_prod,logb_mul (Binf_pos _).ne' (Binf_pos _).ne',neg_add,add_div]

theorem topCost_copies (S : Source) (n : ℕ) (r : ℝ) :
    topCost (copies S n) r = n*topCost S r := by
  induction n with
  | zero =>
    change Rank.U point (fun _ => point) r = _
    rw [Rank.U,increments_zero _ _ _ (by simp),csSup_singleton,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [copies,topCost_prod,ih,Nat.cast_succ,add_mul,one_mul]

end Info.Scale.Copies
