import Cut.ManyDigit
import Cut.BurnLoop
import Cut.TileStart

/-! Bound the number of openings by a potential on the high digits.
The central block has zero cost. At a positive step each of the
six entries on the two removed rows has at most one eighth of the
cost of the terminal being served. -/

namespace Cut.Many
open Finset Tiles
noncomputable section

def Below (r : ℕ) (u : Row) (x : ℤ) := ∀ j, level r (col j u) < level r x

def charge (r h : ℕ) (x : ℤ) := if h < level r x then 8^level r x else 0
def bill (r h : ℕ) (L : List ℤ) := (L.map (charge r h)).sum
def cost (r h : ℕ) (T : Columns) := bill r h (T 0) + bill r h (T 1) + bill r h (T 2)
def rowCost (r h : ℕ) (a : Row) := charge r h a.x + charge r h a.y + charge r h a.z

variable {b h r : ℕ} {u a d : Row} {T U : Columns} {x : ℤ} {i : Fin 3}

theorem lower (hi : h < level r x) (bd : Below r a x) :
    8*rowCost r h a ≤ 3*charge r h x := by
  have one (j) : 8*charge r h (col j a) ≤ charge r h x := by
    rw [charge,charge,if_pos hi]
    split
    · have h := Nat.pow_le_pow_right (n:=8) (by decide) (bd j)
      rwa [Nat.pow_succ,Nat.mul_comm] at h
    · simp
  have p := one 0
  have q := one 1
  have s := one 2
  simp only [col] at p q s
  unfold rowCost
  omega

theorem decreases (hi : h < level r x) (ba : Below r a x) (bd : Below r d x)
    (e : Burn.Change T U a d u) (main : col i u = x) :
    cost r h U < cost r h T := by
  have eq (c) := ((e c).map (charge r h)).sum_eq
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil] at eq
  have eq₀ := eq 0
  have eq₁ := eq 1
  have eq₂ := eq 2
  have upper : charge r h x ≤ rowCost r h u := by
    rw [← main,rowCost]
    rcases col_cases i with rfl | rfl | rfl <;> simp only [col] <;> omega
  have positive : 0 < charge r h x := by rw [charge,if_pos hi]; positivity
  have la := lower hi ba
  have ld := lower hi bd
  unfold rowCost at upper la ld
  simp only [col] at eq₀ eq₁ eq₂
  unfold cost bill
  omega

theorem bill_bound {L : List ℤ} (cap : ∀ x ∈ L, level r x ≤ b) :
    bill r h L ≤ 8^b * (L.filter fun x => decide (h < level r x)).length := by
  induction L with
  | nil => simp [bill]
  | cons x L ih =>
    have bound := ih (fun y hy => cap y (List.mem_cons_of_mem _ hy))
    rw [bill,List.map_cons,List.sum_cons,List.filter_cons]
    rw [bill] at bound
    by_cases large : h < level r x
    · rw [if_pos (decide_eq_true large),List.length_cons,Nat.mul_succ,charge,if_pos large,
        add_comm]
      exact Nat.add_le_add bound (Nat.pow_le_pow_right (by decide) (cap _ List.mem_cons_self))
    · simpa [large,charge] using bound

#print axioms decreases
end
end Cut.Many
