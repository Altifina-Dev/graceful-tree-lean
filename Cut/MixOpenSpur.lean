import Cut.MixOpenPrefix

/-!
The four children with any fixed difference from their predecessor
receive distinct odd shifts modulo eight. This permits planning all
the right depths before paying gaps. In particular every twelfth
index provides a pair of free right depths of opposite parity.
-/

namespace Cut.MixOpen
open Finset
open scoped Classical

def back (i : ℕ) := 3*i/4

theorem back_lt {i : ℕ} (a : 0 < i) : back i < i := by
  unfold back
  omega

def shift (i : ℕ) : ℕ :=
  if i = 0 then 3 else (shift (back i) + 1 + 2*(i%4))%8
termination_by i
decreasing_by exact back_lt (by omega)

theorem shift_zero : shift 0 = 3 := by rw [shift,if_pos rfl]

theorem shift_bound (i : ℕ) : shift i < 8 := by
  rw [shift]
  split <;> omega

theorem shift_step {i : ℕ} (a : 0 < i) :
    shift i = (shift (back i) + 1 + 2*(i%4))%8 := by
  rw [shift,if_neg a.ne']

def spur (L i : ℕ) := L*i + shift i

theorem spur_zero (L : ℕ) : spur L 0 = 3 := by simp [spur,shift_zero]

variable {L i j : ℕ}

theorem spur_bounds (L i : ℕ) : L*i ≤ spur L i ∧ spur L i ≤ L*i+7 := by
  unfold spur
  have := shift_bound i
  omega

theorem leap (l : 16 ≤ L) (a : i < j) : spur L i + 9 ≤ spur L j := by
  have h := Nat.mul_le_mul_left L (show i+1 ≤ j from a)
  rw [Nat.mul_add,Nat.mul_one] at h
  have := spur_bounds L i
  have := spur_bounds L j
  omega

theorem spur_strict (l : 16 ≤ L) : StrictMono (spur L) := by
  intro i j h
  have := leap l h
  omega

theorem spur_parity (l : 2 ∣ L) (a : 0 < i) :
    spur L i % 2 ≠ spur L (back i) % 2 := by
  unfold spur
  have e := Nat.dvd_mul_right_of_dvd l i
  have f := Nat.dvd_mul_right_of_dvd l (back i)
  rw [shift_step a]
  omega

def spare (L h n : ℕ) :=
  if spur L (12*n+2) % 2 = h % 2 then 12*n+2 else 9*n+1

theorem spare_shape (L h n : ℕ) :
    9*n+1 ≤ spare L h n ∧ spare L h n ≤ 12*n+2 ∧ spare L h n % 3 ≠ 0 := by
  unfold spare
  split <;> omega

theorem spare_parity (l : 2 ∣ L) (h n : ℕ) : spur L (spare L h n) % 2 = h%2 := by
  have diff := spur_parity l (show 0 < 12*n+2 by omega)
  rw [show back (12*n+2) = 9*n+1 by unfold back; omega] at diff
  unfold spare
  split <;> omega

theorem spare_inj (L h : ℕ) : Function.Injective (spare L h) := by
  intro i j e
  unfold spare at e
  split at e <;> split at e <;> omega

theorem back_pair {i j : ℕ} (a : back i = back j) (b : i ≠ j) :
    back i % 3 = 0 ∧ (i+1 = j ∨ j+1 = i) := by
  unfold back at *
  have : 3*i/4 = 3*(i/4) ∨ 3*i/4 = 3*(i/4)+1 ∨ 3*i/4 = 3*(i/4)+2 := by omega
  have v : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 := by omega
  rcases v with v|v|v|v <;> omega

#print axioms spare_parity
#print axioms spare_inj

end Cut.MixOpen
