import Cut.PickGrowth

/-!
Between two blocks, restart the comparison at base two, taking
a square root of the error allowance. A fixed number of blocks
therefore suffices independently of the size of the instance.
-/

namespace Cut.Pick.Growth

variable {S : Type*} {E : ℕ → S → ℝ} {size : S → ℕ} {a C δ : ℝ} {b L M stop : ℕ}

private theorem restart {x y g : ℝ} (n : ℕ) (y0 : 0 ≤ y) (g0 : 0 ≤ g) (g3 : g ≤ 3)
    (one : x ≤ 1) (est : x ≤ y^2*g^n) : x ≤ y*2^n := by
  have t : x ≤ (y*2^n)^2 := by
    rw [mul_pow,← pow_mul,Nat.mul_comm, pow_mul]
    exact est.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ g0 (show g ≤ 2^2 by linarith) n) (sq_nonneg _))
  rcases le_total (y*2^n) 1 with h|h
  · exact t.trans (by nlinarith only [h,show 0 ≤ y*2^n by positivity])
  exact one.trans h

theorem envelope (h : Growth E size b (L*M) stop C a)
    (wide : 3*(C*3^b+1) ≤ (L : ℝ)) (m : 0 < M)
    (init : ∀ s, E 0 s = 0)
    (k : ℕ) (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (ha : a ≤ δ^(2^k : ℕ))
    (i : ℕ) (steps : i ≤ k*M) (alive : i ≤ stop) :
    ∀ s, E i s ≤ δ*2^size s := by
  induction k generalizing i δ with
  | zero =>
    have : i = 0 := by simpa using steps
    intro s
    rw [this,init]
    positivity
  | succ k ih =>
    let j := min i (k*M)
    have less : δ^2 ≤ δ := by nlinarith
    rw [pow_succ',pow_mul] at ha
    have start := ih (δ := δ^2) (sq_nonneg _) (less.trans d1) ha j
      (min_le_right _ _) ((min_le_left _ _).trans alive)
    have ha' : a ≤ δ^2 := ha.trans
      (pow_le_of_le_one (sq_nonneg _) (less.trans d1) (by positivity))
    have dur : i-j ≤ M := by
      unfold j
      rw [Nat.succ_mul] at steps
      omega
    have e : j+(i-j) = i := Nat.add_sub_of_le (min_le_left _ _)
    have estimate := h.block wide m ha' (sq_nonneg _) start _ dur (e.le.trans alive)
    rw [e] at estimate
    intro s
    have edge : ((i-j : ℕ) : ℝ)/M ≤ 1 :=
      (div_le_one (by exact_mod_cast m)).mpr (by exact_mod_cast dur)
    exact restart _ d0 (by positivity) (by linarith only [edge]) (h.bound i alive s) (estimate s)

#print axioms envelope

end Cut.Pick.Growth
