import Cut.FiberPairs
import Cut.TilesClear
import Cut.TileStartSplit

/-! Fix the omission fraction after the contraction factor has been
chosen. Rounding the interval down to complete blocks creates a fixed
number of holes, absorbed by increasing the radius threshold. -/

namespace Cut.Fibers
open Tiles

def gap : ℕ := (8000*R).toNat
def batch (cap : ℕ) := gap + 3*cap + 2

/-- All estimates are uniform in F. In particular no expansion of
the integer used to bound the contraction is required. -/
theorem end_scale (F : ℕ) (hf : 0 < F) :
    ∃ D N : ℕ, 0 < D ∧ ∀ r : ℕ, N ≤ r →
      Large r ∧ 2 ≤ r ∧ r/D ≤ r ∧
      2*((F*batch (r/D) : ℕ) : ℤ) ≤ budget r := by
  let B := (10000000*R).toNat
  let D := B*(8*F)
  have bd : 0 < B := by decide
  have hd : 0 < D := Nat.mul_pos bd (Nat.mul_pos (by decide) hf)
  refine ⟨D,max (10^8*R).toNat ((gap+2)*D),hd,?_⟩
  intro r hr
  obtain ⟨large,bulk⟩ := max_le_iff.mp hr
  have n : gap+2 ≤ r/D := (Nat.le_div_iff_mul_le hd).mpr bulk
  have h : batch (r/D) ≤ 4*(r/D) := by unfold batch; omega
  have scaled : 2*(F*batch (r/D)) ≤ r/B := by
    apply (Nat.le_div_iff_mul_le bd).mpr
    calc
      _ ≤ 2*(F*(4*(r/D)))*B :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))
      _ = D*(r/D) := by unfold D; ring
      _ ≤ r := Nat.mul_div_le _ _
  have small := Nat.div_le_self r D
  refine ⟨by unfold Large; omega,by omega,small,?_⟩
  have eq : (B : ℤ) = 10000000*R := Int.toNat_of_nonneg (by decide)
  have e := Int.ofNat_le.mpr scaled
  rw [Int.natCast_ediv,eq] at e
  unfold budget
  omega

variable {m : ℤ} {s b n : ℕ}

/-- The supply bound for contractions is stronger than both bounds
used by the central release. -/
theorem terminal_scale (big : Large m) (room : 2*(n : ℤ) ≤ budget m)
    (hs : s ≤ n) (hb : b ≤ n) :
    10^10 ≤ m/500 ∧ 10000000*(s : ℤ) ≤ m/500 ∧ (b : ℤ) ≤ m/500/1000000 := by
  unfold Large at big
  unfold budget at room
  unfold R P Q at *
  omega

theorem start_scale {r cap : ℕ} {D : Columns} {L : List Row} (input : Targets r cap D)
    (hr : 2 ≤ r) (hc : cap ≤ r) (distinct : Distinct L)
    (bound : ∀ a ∈ L, ∀ i, |col i a| ≤ (r : ℤ))
    (dense : 2*(r : ℤ)+1 ≤ (L.length : ℤ)+8000*R) :
    ∃ (alive blocked : List Row) (term : Columns),
      L.Perm (blocked ++ alive) ∧ blocked.length ≤ batch cap ∧
      (∀ i, (D i).Perm (term i ++ alive.map (col i))) ∧
      ∀ i, 2 ≤ (term i).length ∧ (term i).length ≤ batch cap := by
  have enough := input.enough
  have size : 2*r+1 ≤ L.length+gap := by unfold gap; omega
  obtain ⟨alive,blocked,term,p,cost,cover,sz⟩ := start_two input distinct bound size (by omega)
  exact ⟨alive,blocked,term,p.trans List.perm_append_comm,by unfold batch; omega,cover,sz⟩

#print axioms end_scale
#print axioms terminal_scale
#print axioms start_scale

end Cut.Fibers
