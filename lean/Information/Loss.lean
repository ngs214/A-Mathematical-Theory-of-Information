import Information.Game
import Information.ScaleMap
import Mathlib.Data.Fintype.Powerset

noncomputable section
open Finset
open scoped Classical
namespace Info
variable {I Y S Z R : Type} [Fintype I] [Fintype Y] [Fintype S] [Fintype Z] [Fintype R]

def combine (w : Law R) (A : R → Channel S Z) : Channel S Z := fun s =>
  ⟨fun z => ∑ r, w.p r * (A r s).p z,fun z =>
    sum_nonneg fun r _ => mul_nonneg (w.nonneg r) ((A r s).nonneg z),
    by rw [sum_comm]; simp [← mul_sum,Law.total]⟩

abbrev Rule (I Y S Z : Type) := (S → I) × (Y → Z)
def play (A : Channel I Y) (r : Rule I Y S Z) : Channel S Z :=
  fun s => (A (r.1 s)).map r.2

theorem sim_mix (A : Channel I Y) (B : Channel S Z) :
    Sim A B ↔ ∃ w : Law (Rule I Y S Z), ∀ s z, (B s).p z = (combine w (play A) s).p z := by
  constructor
  · rintro ⟨R,fR,p,e,d,h⟩
    refine ⟨p.map (fun r => (e r,d r)),fun s z => ?_⟩
    rw [h]
    exact (Scale.push_avg p (fun r => (e r,d r)) (fun a => (play A a s).p z)).symm
  · rintro ⟨w,h⟩
    exact ⟨_,inferInstance,w,Prod.fst,Prod.snd,h⟩

def short (t : ℝ) (p q : Law Z) (E : Finset Z) := p.mass E - t*q.mass E

theorem common_eq (t : ℝ) (p q : Law Z) :
    1 - common t p q = ∑ z, max (p.p z - t*q.p z) 0 := by
  unfold common
  conv_lhs => lhs; rw [← p.total]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  rcases le_total (p.p z) (t*q.p z) with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h),sub_self]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]

theorem short_max (t : ℝ) (p q : Law Z) :
    IsGreatest (Set.range (short t p q)) (1 - common t p q) := by
  rw [common_eq]
  constructor
  · refine ⟨univ.filter (fun z => t*q.p z ≤ p.p z),?_⟩
    unfold short Law.mass
    rw [mul_sum, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split
    · next h => exact (max_eq_left (sub_nonneg.mpr h)).symm
    · next h => exact (max_eq_right (sub_nonpos.mpr (le_of_not_ge h))).symm
  · rintro _ ⟨E,rfl⟩
    unfold short Law.mass
    rw [mul_sum,← sum_sub_distrib]
    exact (sum_le_sum (fun _ _ => le_max_left _ (0:ℝ))).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun _ _ _ => le_max_right _ _))

theorem tv_common (p q : Law Z) : TV p q = 1 - common 1 p q := by
  have he : common 1 q p = common 1 p q := by simp [common,min_comm]
  apply IsGreatest.csSup_eq
  obtain ⟨E,h⟩ := (short_max 1 p q).1
  have hp := (short_max 1 p q).2 (Set.mem_range_self (∅ : Finset Z))
  simp only [short, Law.mass, sum_empty,mul_zero,sub_zero] at hp
  constructor
  · refine ⟨E,?_⟩
    simp only [short,one_mul] at h
    dsimp
    rw [h,abs_of_nonneg hp]
  · rintro _ ⟨U,rfl⟩
    have h1 := (short_max 1 p q).2 (Set.mem_range_self U)
    have h2 := (short_max 1 q p).2 (Set.mem_range_self U)
    rw [he] at h2
    simp only [short,one_mul] at h1 h2
    exact abs_le.mpr ⟨by linarith,h1⟩

def test (t : ℝ) (B C : Channel S Z) (j : S × Finset Z) :=
  short t (B j.1) (C j.1) j.2

theorem mixed_test (w : Law R) (A : R → Channel S Z) (B : Channel S Z)
    (t : ℝ) (j : S × Finset Z) :
    test t B (combine w A) j = ∑ r, w.p r * test t B (A r) j := by
  unfold test short Law.mass
  simp only [mul_sub,sum_sub_distrib,← sum_mul,w.total,one_mul]
  congr 1
  simp only [combine,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [Nonempty S]

def worst (t : ℝ) (B C : Channel S Z) := peak (test t B C)

theorem worst_eq (t : ℝ) (B C : Channel S Z) :
    worst t B C = 1 - sInf (Set.range fun s => common t (B s) (C s)) := by
  have hg : IsLeast (Set.range fun s => common t (B s) (C s)) (1 - worst t B C) := by
    have bound (s : S) : 1 - common t (B s) (C s) ≤ worst t B C := by
      obtain ⟨E,h⟩ := (short_max t (B s) (C s)).1
      exact h.ge.trans (le_peak (test t B C) (s,E))
    constructor
    · obtain ⟨⟨s,E⟩,h⟩ := at_peak (test t B C)
      have hh : worst t B C ≤ 1 - common t (B s) (C s) :=
        h.le.trans ((short_max t (B s) (C s)).2 (Set.mem_range_self E))
      exact ⟨s,by dsimp; linarith [bound s]⟩
    · rintro _ ⟨s,rfl⟩
      dsimp
      linarith [bound s]
  rw [hg.csInf_eq]
  ring

theorem worst_nonneg (t : ℝ) (B C : Channel S Z) : 0 ≤ worst t B C := by
  have h := le_peak (test t B C) (Classical.arbitrary S, ∅)
  simpa only [test,short,Law.mass,sum_empty,mul_zero,sub_zero] using h

variable [Nonempty I] [Nonempty Z]

theorem loss_game (t : ℝ) (A : Channel I Y) (B : Channel S Z) :
    (∃ C : Channel S Z, Sim A C ∧ worst t B C = loss t A B) ∧
    (∀ C : Channel S Z, Sim A C → loss t A B ≤ worst t B C) ∧
    (∃ q : Law (S × Finset Z), ∀ r : Rule I Y S Z,
      loss t A B ≤ ∑ j, q.p j * test t B (play A r) j) := by
  obtain ⟨v,p,q,hp,hq⟩ := minimax (fun r : Rule I Y S Z => test t B (play A r))
  let P := combine p (play A)
  have hP : Sim A P := (sim_mix _ _).mpr ⟨p,fun _ _ => rfl⟩
  have hmin (C : Channel S Z) (hc : Sim A C) : v ≤ worst t B C := by
    obtain ⟨w,hw⟩ := (sim_mix _ _).mp hc
    have hu : (∑ j, q.p j * test t B C j) ≤ worst t B C := q.avg_le _ (le_peak _)
    apply le_trans _ hu
    have he (j) : test t B C j = ∑ r, w.p r * test t B (play A r) j := by
      rw [← mixed_test]
      simp only [test,short,Law.mass,hw]
    simp only [he,mul_sum]
    rw [sum_comm]
    calc
      v = ∑ r, w.p r * v := by rw [← sum_mul,w.total,one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun r _ => ?_
        apply (mul_le_mul_of_nonneg_left (hq r) (w.nonneg r)).trans
        rw [mul_sum]
        exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  have heq : worst t B P = v := le_antisymm
    (peak_le _ (fun j => by unfold P; rw [mixed_test]; exact hp j)) (hmin P hP)
  have hl : overlap t A B = 1 - v := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨P,hP,by linarith [worst_eq t B P]⟩,?_⟩
    rintro _ ⟨C,hc,rfl⟩
    linarith [hmin C hc,worst_eq t B C]
  have hval : loss t A B = v := by unfold loss; rw [hl]; ring
  rw [hval]
  exact ⟨⟨P,hP,heq⟩,hmin,q,hq⟩

theorem loss_nonneg (t : ℝ) (A : Channel I Y) (B : Channel S Z) :
    0 ≤ loss t A B := by
  obtain ⟨C,_,h⟩ := (loss_game t A B).1
  exact (worst_nonneg t B C).trans_eq h
end Info
