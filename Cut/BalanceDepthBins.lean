import Cut.BalanceDepthBase
import Mathlib.Algebra.Order.Ring.Abs

/-!
Take J = 2j and use the even-indexed midpoints. In units of W/(4j)
the centers are 4i+1, 4j-4i-1 and |4j-8i-2| for i = 0,…,j-1.
Each of the three rules gives a permutation of the j bins of width
four, with every center at least one unit from either bin boundary.
-/

namespace Cut.BalanceDepth

abbrev Phase := Option Bool

variable {j : ℕ}

def code (k : Phase) (i : Fin j) : ℤ := match k with
  | some false => 4*(i.val : ℤ)+1
  | some true => 4*(j : ℤ)-4*i.val-1
  | none => |4*(j : ℤ)-8*i.val-2|

theorem code_range (k : Phase) (i : Fin j) :
    1 ≤ code k i ∧ code k i < 4*j ∧ code k i % 4 ≠ 0 := by
  rcases k with _ | (_|_) <;> simp only [code,abs_eq_max_neg] <;> omega

def bin (k : Phase) (i : Fin j) : Fin j :=
  ⟨(code k i / 4).toNat,by have := code_range k i; omega⟩

theorem code_bound (k : Phase) (i : Fin j) :
    4*((bin k i).val : ℤ)+1 ≤ code k i ∧ code k i + 1 ≤ 4*((bin k i).val+1 : ℤ) := by
  have := code_range k i
  simp only [bin]
  omega

theorem bin_inj (k : Phase) : Function.Injective (bin (j := j) k) := by
  intro i l eq
  have a := code_bound k i
  have b := code_bound k l
  rw [eq] at a
  apply Fin.ext
  rcases k with _ | (_|_) <;> simp only [code,abs_eq_max_neg] at a b <;> omega

theorem bin_onto (k : Phase) : Function.Surjective (bin (j := j) k) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨bin_inj k,rfl⟩).2

def center (w : ℕ) (k : Phase) (i : Fin j) := code k i * (w : ℤ)

theorem center_low {w : ℕ} (k : Phase) (i : Fin j) : (w : ℤ) ≤ center w k i := by
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (code_range k i).1
    (Int.natCast_nonneg w)

theorem center_even {w : ℕ} (e : w%2 = 0) (k : Phase) (i : Fin j) :
    center w k i % 2 = 0 := by
  have ew : (w : ℤ)%2 = 0 := by omega
  rw [center,Int.mul_emod,ew,mul_zero]
  rfl

theorem center_internal (w : ℕ) (i : Fin j) :
    |center w (some false) i - center w (some true) i| = center w none i := by
  rw [abs_sub_comm,center,center,center,← sub_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg w)]
  have e : code (some true) i - code (some false) i = 4*(j : ℤ)-8*i.val-2 := by
    simp only [code]
    omega
  rw [e]
  rfl

theorem in_bin {w : ℕ} {k : Phase} {i : Fin j} {t : ℤ}
    (near : |t-center w k i| < w) :
    4*(w : ℤ)*(bin k i).val < t ∧ t < 4*(w : ℤ)*((bin k i).val+1 : ℤ) := by
  obtain ⟨a,b⟩ := code_bound k i
  have x := mul_le_mul_of_nonneg_right a (Int.natCast_nonneg w)
  have y := mul_le_mul_of_nonneg_right b (Int.natCast_nonneg w)
  rw [abs_lt] at near
  unfold center at near
  constructor <;> linarith

#print axioms bin_onto
#print axioms center_internal
#print axioms in_bin

end Cut.BalanceDepth
