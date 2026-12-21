import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! The symmetric weighting for triples of sum zero. At fixed x enlarging
the radius adds exactly two pairs, both of maximal weight. -/
namespace Cut.Intervals
open Finset

def mag (x : ℤ) := max x (-x)
def width (x y z : ℤ) := max (mag x) (max (mag y) (mag z))

def left (n x : ℤ) := -n + max 0 (-x)
def right (n x : ℤ) := n - max 0 x

def row (n x : ℤ) := Icc (left n x) (right n x)

theorem legal (n x y : ℤ) : y ∈ row n x ↔ mag y ≤ n ∧ mag (-x-y) ≤ n := by
  rw [row,mem_Icc]
  unfold left right mag
  omega

theorem side (x n : ℤ) (h : mag x ≤ n) : left n x ≤ right n x := by
  unfold mag at h
  unfold left right
  omega

theorem base (x : ℤ) :
    ∑ y ∈ row (mag x) x, width x y (-x-y) = mag x * (mag x + 1) := by
  have he (y : ℤ) (hy : y ∈ row (mag x) x) : width x y (-x-y) = mag x := by
    obtain ⟨hl,hr⟩ := (legal _ _ _).mp hy
    exact max_eq_left (max_le hl hr)
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,row,Int.card_Icc,Int.toNat_of_nonneg
    (show 0 ≤ right (mag x) x + 1 - left (mag x) x by have := side x (mag x) le_rfl; omega)]
  have hl : right (mag x) x + 1 - left (mag x) x = mag x + 1 := by
    unfold left right mag; omega
  rw [hl,mul_comm]

theorem grow (x n : ℤ) (h : mag x ≤ n) :
    ∑ y ∈ row (n+1) x, width x y (-x-y) =
      (∑ y ∈ row n x, width x y (-x-y)) + 2*(n+1) := by
  let a := left n x - 1
  let b := right n x + 1
  have hi := side x n h
  have hf : row (n+1) x = insert a (insert b (row n x)) := by
    ext y
    simp only [row,mem_Icc,mem_insert,a,b,left,right]
    unfold left right at hi
    omega
  have ha : a ∉ insert b (row n x) := by simp only [mem_insert,row,mem_Icc,a,b]; omega
  have hb : b ∉ row n x := by simp [row,b]
  have hw (y : ℤ) (hy : y ∈ row (n+1) x) (hm : y ∉ row n x) :
      width x y (-x-y) = n+1 := by
    rw [legal] at hy hm
    unfold width; omega
  rw [hf,sum_insert ha,sum_insert hb,
    hw a (by rw [hf];simp) (fun u => ha (mem_insert_of_mem u)),
    hw b (by rw [hf];simp) hb]
  ring

theorem normalization (x n : ℤ) (h : mag x ≤ n) :
    ∑ y ∈ row n x, width x y (-x-y) = n*(n+1) := by
  suffices hh : ∀ t : ℕ, ∑ y ∈ row (mag x + t) x, width x y (-x-y) =
      (mag x + t)*(mag x + t+1) by
    simpa only [show mag x + ((n-mag x).toNat : ℤ) = n by omega] using hh (n-mag x).toNat
  intro t
  induction t with
  | zero => simpa using base x
  | succ t ih =>
    rw [Nat.cast_succ,← add_assoc,grow x _ (by omega),ih]
    ring

end Cut.Intervals

#print axioms Cut.Intervals.normalization
