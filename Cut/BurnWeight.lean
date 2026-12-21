import Cut.FiberContract

/-!
A weight for the contraction induction. A terminal in the central
interval has height zero. Moving to a smaller entry of either opened
row decreases the height by at least one, so even all six entries
together weigh less than the original terminal.
-/

namespace Cut.Burn

open Fibers Tiles

abbrev Columns := Fin 3 → List ℤ

def limit : ℕ := (8^100)^7

def factor : ℕ := 1+6*limit

theorem factor_pos : 0 < factor := by unfold factor; omega

theorem shrink : (500:ℤ)*99^(100*7) ≤ 100^(100*7) := by
  rw [pow_mul,pow_mul]
  have h : (500:ℕ)*(99^100)^7 ≤ (100^100)^7 := by decide
  exact_mod_cast h

theorem expires (m x : ℤ) (hx : |x| ≤ m) :
    500*|x| *99^(100*7) ≤ m*100^(100*7) := by
  calc
    _ = |x| *(500*99^(100*7)) := by rw [mul_comm 500 |x|,mul_assoc]
    _ ≤ |x| *100^(100*7) := Int.mul_le_mul_of_nonneg_left shrink (abs_nonneg x)
    _ ≤ _ := Int.mul_le_mul_of_nonneg_right hx (Int.pow_nonneg (by decide))

theorem exists_height (m x : ℤ) :
    ∃ n : ℕ, |x| ≤ m → 500*|x| *99^n ≤ m*100^n := ⟨100*7,expires m x⟩

noncomputable def height (m x : ℤ) := Nat.find (exists_height m x)

noncomputable def weight (m x : ℤ) := 8^height m x

noncomputable def cost (m : ℤ) (T : Columns) :=
  ((T 0).map (weight m)).sum + ((T 1).map (weight m)).sum + ((T 2).map (weight m)).sum

variable {m x y : ℤ}

private theorem bound_power {h a b : ℕ} (e : h ≤ a*b) : 8^h ≤ ((8:ℕ)^a)^b :=
  (Nat.pow_le_pow_right (by decide : 0 < 8) e).trans_eq (pow_mul _ _ _)

theorem weight_le (m x : ℤ) : weight m x ≤ limit := by
  have h : height m x ≤ 100*7 := Nat.find_min' (exists_height m x) (expires m x)
  exact bound_power h

theorem below_height (hx : |x| ≤ m) (large : m/500 < |x|) (smaller : 100*|y| ≤ 99*|x|) :
    height m y < height m x := by
  have t := Nat.find_spec (exists_height m x) hx
  change 500*|x| *99^(height m x) ≤ m*100^(height m x) at t
  cases h : height m x with
  | zero =>
    rw [h,pow_zero,pow_zero,mul_one,mul_one] at t
    omega
  | succ n =>
    rw [h,pow_succ,pow_succ] at t
    apply Nat.lt_succ_of_le
    apply Nat.find_min' (exists_height m y)
    intro _
    apply Int.le_of_mul_le_mul_left (a := 100) _ (by decide)
    calc
      _ = (500*99^n)*(100*|y|) := by ring
      _ ≤ (500*99^n)*(99*|x|) := Int.mul_le_mul_of_nonneg_left smaller
        (Int.mul_nonneg (by decide) (Int.pow_nonneg (by decide)))
      _ = 500*|x| *(99^n*99) := by ring
      _ ≤ m*(100^n*100) := t
      _ = _ := by ring

theorem smaller_weight (hx : |x| ≤ m) (large : m/500 < |x|) (smaller : 100*|y| ≤ 99*|x|) :
    8*weight m y ≤ weight m x := by
  have := Nat.pow_le_pow_right (n := 8) (by decide) (below_height hx large smaller)
  rw [Nat.pow_succ,Nat.mul_comm] at this
  exact this

theorem list_bound (m : ℤ) (xs : List ℤ) :
    (xs.map (weight m)).sum ≤ limit*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    have := weight_le m x
    omega

theorem cost_bound (m : ℤ) {T : Columns} {d : ℕ} (size : ∀ i, (T i).length ≤ d) :
    cost m T ≤ 3*(limit*d) := by
  have bound c := (list_bound m (T c)).trans (Nat.mul_le_mul_left _ (size c))
  unfold cost
  have := bound 0
  have := bound 1
  have := bound 2
  omega

#print axioms weight_le
#print axioms smaller_weight
#print axioms cost_bound

end Cut.Burn
