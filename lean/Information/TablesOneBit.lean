import Information.BlockOrbit
noncomputable section
open Finset
namespace Info.OneBit

/-- 0 is the merged class, 1 and 2 are the other two points in order. -/
abbrev Table := Fin 3 × Fin 3

def name (y : Point) : Table :=
  (if y = 2 then 1 else if y = 3 then 2 else 0,
   if y = 0 then 1 else if y = 1 then 2 else 0)

def reply (j : Bool) (u : Table) := if j then u.2 else u.1

def win (j : Bool) (x : Pair4) (u : Table) : ℕ :=
  if ∃ y ∈ x.val, reply j (name y) = reply j u then 1 else 0

def both (x : Pair4) (u : Table) := win false x u + win true x u

def hit (x : Pair4) (a b : Table) := max (both x a) (both x b)

def split (a b : Table) : Prop := a.1 = 0 ∧ a.2 ≠ 0 ∧ b.1 ≠ 0 ∧ b.2 = 0

instance (a b : Table) : Decidable (split a b) := by unfold split; infer_instance

def complement (a b : Table) : Pair4 :=
  ⟨{if a.2 = 1 then 1 else 0,if b.1 = 1 then 3 else 2},
    by split_ifs <;> decide⟩

set_option maxHeartbeats 2000000 in
theorem forced : ∀ a b, hit (splitPair 0) a b = 2 → hit (splitPair 1) a b = 2 →
    split a b ∨ split b a := by decide

theorem complement_loss : ∀ a b, split a b → hit (complement a b) a b < 2 := by decide

theorem misses (a b : Table) : ∃ x, hit x a b < 2 := by
  have hb : ∀ x a b, hit x a b ≤ 2 := by
    intro x u v
    unfold hit both win
    split_ifs <;> omega
  by_contra! h
  have he : ∀ x, hit x a b = 2 := fun x => le_antisymm (hb _ _ _) (h x)
  rcases forced a b (he _) (he _) with k|k
  · exact not_lt_of_ge (h _) (complement_loss a b k)
  · have hh := complement_loss b a k
    rw [hit,max_comm] at hh
    exact not_lt_of_ge (h _) hh

theorem eleven (e : Pair4 → Fin 2) (d : Fin 2 → Table) :
    (∑ x, both x (d (e x))) ≤ 11 := by
  have hu : ∀ x, both x (d (e x)) ≤ hit x (d 0) (d 1) := by
    intro x
    unfold hit
    rcases (show e x = 0 ∨ e x = 1 by omega) with k|k
    · rw [k]; exact le_max_left _ _
    rw [k]; exact le_max_right _ _
  obtain ⟨i,hi⟩ := misses (d 0) (d 1)
  have hk : (∑ x, both x (d (e x))) < ∑ _x : Pair4, (2:ℕ) := by
    apply sum_lt_sum _ ⟨i,mem_univ _,(hu _).trans_lt hi⟩
    intro x _
    unfold both win
    split_ifs <;> omega
  have hc : Fintype.card Pair4 = 6 := by decide
  simpa [hc,Nat.lt_succ_iff] using hk

def decode (b : Fin 2) : Table := if b = 0 then (0,1) else (1,0)

def encode (b : Bool) (x : Pair4) : Fin 2 :=
  if both x (decode 0) = 2 then 0 else if both x (decode 1) = 2 then 1 else if b then 1 else 0

theorem exceptional : ∀ x : Pair4, (encode false x ≠ encode true x) ↔ x.val = {1,3} := by decide

theorem exact_count : ∀ j, (∑ x, win j x (decode (encode false x))) +
    (∑ x, win j x (decode (encode true x))) = 11 := by decide

def informed (j : Bool) (x : Pair4) : Fin 2 := if win j x (0,0) = 1 then 0 else 1

def informed_decode (b : Fin 2) : Table := if b = 0 then (0,0) else (1,1)

theorem informed_perfect : ∀ j x, win j x (informed_decode (informed j x)) = 1 := by decide

theorem point_perfect (j : Bool) (x : Pair4) (y : Point) (hy : y ∈ x.val) :
    win j x (name y) = 1 := if_pos ⟨y,hy,rfl⟩

end Info.OneBit
