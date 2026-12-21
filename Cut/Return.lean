import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A purely integer estimate for the return to weight zero on each arm
in Section 17. It suffices for the uniform constant in the finite inequality.
For an arm with an odd number of internal values, split its middle value
equally between the two estimates. -/

namespace Cut.Spider
open List

def mass (a : List ℤ) := (a.map (fun x => x^2)).sum

def bridge (x : ℤ) : List ℤ → ℤ → ℤ
  | [], y => (x-y)^2
  | a :: as, y => (x-a)^2 + bridge a as y

/-- Cost of walking down a list and then back to zero. -/
def down (as : List ℤ) := bridge (as.headD 0) as 0

@[simp] theorem down_nil : down [] = 0 := by simp [down,bridge]

@[simp] theorem down_cons (a : ℤ) (as : List ℤ) :
    down (a :: as) = (a - as.headD 0)^2 + down as := by
  cases as <;> simp [down,bridge]

theorem down_nonneg (as : List ℤ) : 0 ≤ down as := by
  induction as with
  | nil => simp
  | cons a as ih => rw [down_cons]; exact add_nonneg (sq_nonneg _) ih

theorem mass_cons (a : ℤ) (as : List ℤ) : mass (a :: as) = a^2 + mass as := by
  simp [mass]

theorem bound_next {n x y E : ℤ} (hn : 0 ≤ n) (he : 0 ≤ E) (h : y^2 ≤ n*E) :
    x^2 ≤ (n+1)*((x-y)^2 + E) := by
  rcases hn.eq_or_lt with hz | hp
  · rw [← hz, zero_mul] at h
    have hy : y = 0 := by nlinarith
    rw [← hz, hy]
    nlinarith
  · apply le_of_mul_le_mul_left _ hp
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ n+1 by omega),
      sq_nonneg (n*(x-y)-y)]

theorem head_cost (as : List ℤ) : (as.headD 0)^2 ≤ (as.length : ℤ) * down as := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [down_cons, length_cons, Nat.cast_add, Nat.cast_one]
    exact bound_next (by omega) (down_nonneg as) ih

theorem half_cost (as : List ℤ) :
    2 * mass as ≤ (as.length : ℤ) * (as.length+1 : ℤ) * down as := by
  induction as with
  | nil => simp [mass]
  | cons a as ih =>
    have h := head_cost (a :: as)
    simp only [length_cons, Nat.cast_add, Nat.cast_one, headD_cons, down_cons] at h
    rw [mass_cons, length_cons, Nat.cast_add, Nat.cast_one, down_cons]
    have hn : 0 ≤ (as.length : ℤ) * (as.length + 1 : ℤ) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [ih,h,mul_nonneg hn (sq_nonneg (a - as.headD 0))]

theorem center_cost (x : ℤ) (as : List ℤ) :
    2 * mass as + x^2 ≤ (as.length+1 : ℤ)^2 * down (x :: as) := by
  have h := head_cost (x :: as)
  simp only [length_cons, Nat.cast_add, Nat.cast_one, headD_cons, down_cons] at h
  rw [down_cons]
  have hn : 0 ≤ (as.length : ℤ) * (as.length + 1 : ℤ) :=
    mul_nonneg (by omega) (by omega)
  nlinarith only [half_cost as,h,mul_nonneg hn (sq_nonneg (x - as.headD 0))]

theorem split_bridge (a b x : ℤ) (xs ys : List ℤ) :
    bridge a (xs ++ x :: ys) b = bridge a xs x + bridge x ys b := by
  induction xs generalizing a with
  | nil => simp [bridge]
  | cons u us ih => simp only [cons_append,bridge,ih,add_assoc]

theorem reversed (a b : ℤ) (xs : List ℤ) :
    bridge a xs.reverse b = bridge b xs a := by
  induction xs generalizing b with
  | nil => simp [bridge]; ring
  | cons x xs ih =>
    rw [reverse_cons, split_bridge, ih, bridge, bridge]
    ring

theorem down_bridge (x : ℤ) (xs : List ℤ) : down (x :: xs) = bridge x xs 0 := by
  simp [down,bridge]

theorem mass_reverse (xs : List ℤ) : mass xs.reverse = mass xs := by
  simp [mass]

theorem mass_append (xs ys : List ℤ) : mass (xs ++ ys) = mass xs + mass ys := by
  simp [mass]

theorem two_halves (xs ys : List ℤ) :
    bridge 0 (xs.reverse ++ ys) 0 =
      down xs + down ys + (xs.headD 0 - ys.headD 0)^2 := by
  cases ys with
  | nil =>
    rw [append_nil,reversed]
    cases xs with
    | nil => simp [bridge]
    | cons x xs => rw [bridge,down_bridge]; simp; ring
  | cons y ys =>
    rw [split_bridge,reversed,down_bridge]
    cases xs with
    | nil => rw [bridge]; simp; ring
    | cons x xs => rw [bridge,down_bridge]; simp; ring

/-- Twice the mass is at most floor(L^2/4) times the cost, where
L is the number of steps counting the final return. -/
theorem return_cost (as : List ℤ) :
    2 * mass as ≤ ((((as.length+1)^2/4 : ℕ) : ℤ)) * bridge 0 as 0 := by
  let k := as.length / 2
  let xs := (as.take k).reverse
  have hx : xs.length = k := by simp [xs,k]; omega
  have hsplit : as = xs.reverse ++ as.drop k := by simp [xs]
  have hn : as.length = 2*k ∨ as.length = 2*k+1 := by unfold k; omega
  rcases hn with hn | hn
  · let ys := as.drop k
    have hy : ys.length = k := by simp [ys]; omega
    have hnum : (as.length+1)^2/4 = k*(k+1) := by
      rw [hn,show (2*k+1)^2 = k*(k+1)*4+1 by ring]
      omega
    have hxs := half_cost xs
    have hys := half_cost ys
    rw [hx] at hxs
    rw [hy] at hys
    rw [hnum,Nat.cast_mul,Nat.cast_add,Nat.cast_one,hsplit,
      mass_append,mass_reverse,two_halves]
    change 2*(mass xs + mass ys) ≤ (k : ℤ)*(k+1)*
      (down xs + down ys + (xs.headD 0 - ys.headD 0)^2)
    have h0 : 0 ≤ (k : ℤ)*(k+1) := mul_nonneg (by omega) (by omega)
    nlinarith only [hxs,hys,mul_nonneg h0 (sq_nonneg (xs.headD 0 - ys.headD 0))]
  · have hs : (as.drop k).length = k+1 := by rw [length_drop]; omega
    obtain ⟨x,ys,hys⟩ : ∃ x ys, as.drop k = x :: ys := by
      cases h : as.drop k with
      | nil => rw [h,length_nil] at hs; omega
      | cons x ys => exact ⟨x,ys,rfl⟩
    rw [hys,length_cons] at hs
    have hy : ys.length = k := by omega
    have hnum : (as.length+1)^2/4 = (k+1)^2 := by
      rw [hn,show (2*k+1+1)^2 = (k+1)^2*4 by ring]
      omega
    have hx' := center_cost x xs
    have hy' := center_cost x ys
    rw [hx,down_bridge] at hx'
    rw [hy,down_bridge] at hy'
    rw [hnum,Nat.cast_pow,Nat.cast_add,Nat.cast_one,hsplit,hys,mass_append,
      mass_reverse,mass_cons,split_bridge,reversed]
    nlinarith only [hx',hy']

end Cut.Spider

#print axioms Cut.Spider.return_cost
