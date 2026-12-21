import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Controlling the errors for simultaneous survival. The error for a
set of size s is coupled to errors for sets of size up to s+b.
Over a short time interval compare all of them at once with a
multiple of g^s, where g moves from two to three.
-/

namespace Cut.Pick

private theorem slope {x y : ℝ} (n : ℕ) (hx : 0 ≤ x) (h : x ≤ y) :
    (n : ℝ) * (y-x) * x^n ≤ x*(y^n-x^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := mul_le_mul_of_nonneg_right ih hx
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h n)
      (mul_nonneg hx (sub_nonneg.mpr h))
    rw [Nat.cast_succ,pow_succ,pow_succ]
    linarith only [h₁,h₂]

private theorem room (n : ℕ) {x : ℝ} (hx : 2 ≤ x) : (n : ℝ) ≤ x^n := by
  have h : n < 2^n := Nat.lt_two_pow_self
  have t : (n : ℝ) ≤ 2^n := by exact_mod_cast h.le
  exact t.trans (pow_le_pow_left₀ (by norm_num) hx n)

variable {C δ : ℝ} {M L b : ℕ}

private theorem increment {x y : ℝ} (n : ℕ) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (wide : 3*(C*3^b+1) ≤ (L : ℝ)) (m : 0 < M)
    (lo : 2 ≤ x) (hi : x ≤ 3) (step : y-x = (M : ℝ)⁻¹) :
    C*n*(δ*x^(n+b)) + δ*n^2 ≤
      ((L*M : ℕ) : ℝ) * (δ*y^n - δ*x^n) := by
  have xm : 0 ≤ x := by linarith
  have xy : x ≤ y := sub_nonneg.mp (by rw [step]; positivity)
  have diff : 0 ≤ y^n-x^n := sub_nonneg.mpr (pow_le_pow_left₀ xm xy n)
  have md : 0 < (M : ℝ) := by exact_mod_cast m
  have growth : (n : ℝ)*x^n ≤ 3*M*(y^n-x^n) := by
    have h := mul_le_mul_of_nonneg_left (slope n xm xy) md.le
    rw [step,show (M : ℝ)*(n*(M : ℝ)⁻¹*x^n) = n*x^n by
      rw [show (M : ℝ)*(n*(M : ℝ)⁻¹*x^n) = M*(M : ℝ)⁻¹*(n*x^n) by ring,mul_inv_cancel₀ md.ne',one_mul]] at h
    linarith only [h,mul_le_mul_of_nonneg_left hi (mul_nonneg md.le diff)]
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ xm hi b)
    (show 0 ≤ C*n*(δ*x^n) by positivity)
  have f := mul_le_mul_of_nonneg_right (room n lo) (show 0 ≤ δ*n by positivity)
  have r := mul_le_mul_of_nonneg_right growth (show 0 ≤ δ*(C*3^b+1) by positivity)
  have w := mul_le_mul_of_nonneg_right wide (show 0 ≤ δ*M*(y^n-x^n) by positivity)
  rw [Nat.cast_mul,pow_add]
  linarith only [e,f,r,w]

variable {S : Type*} {E : ℕ → S → ℝ} {size : S → ℕ} {a : ℝ} {m stop : ℕ}

structure Growth (E : ℕ → S → ℝ) (size : S → ℕ) (b m stop : ℕ) (C a : ℝ) : Prop where
  rate : 0 ≤ C
  bound : ∀ i ≤ stop, ∀ s, E i s ≤ 1
  next : ∀ i < stop, ∀ s r, 0 ≤ r →
    (∀ t, size t ≤ size s+b → E i t ≤ r) →
    m * (E (i+1) s - E i s) ≤ C * size s * r + a * size s ^ 2

namespace Growth

theorem block (h : Growth E size b (L*M) stop C a)
    (wide : 3*(C*3^b+1) ≤ (L : ℝ)) (m : 0 < M)
    (ha : a ≤ δ) (hδ : 0 ≤ δ)
    {t : ℕ} (start : ∀ s, E t s ≤ δ*2^size s)
    (i : ℕ) (short : i ≤ M) (alive : t+i ≤ stop) :
    ∀ s, E (t+i) s ≤ δ*(2+(i : ℝ)/M)^size s := by
  induction i with
  | zero => simpa using start
  | succ i ih =>
    intro s
    let x := 2+(i : ℝ)/M
    let y := 2+((i+1 : ℕ) : ℝ)/M
    have mp : 0 < (M : ℝ) := by exact_mod_cast m
    have low : 2 ≤ x := le_add_of_nonneg_right (by positivity)
    have top : x ≤ 3 := by
      have c : (i : ℝ) ≤ M := by exact_mod_cast Nat.le_of_succ_le short
      exact add_le_of_le_sub_left (by linarith only [(div_le_one mp).mpr c])
    have xp : 1 ≤ x := by linarith
    have step : y-x = (M : ℝ)⁻¹ := by
      unfold x y
      rw [Nat.cast_succ,div_eq_mul_inv,div_eq_mul_inv]
      ring
    have prior := ih (by omega) (by omega)
    have now := h.next (t+i) (by omega) s (δ*x^(size s+b)) (by positivity)
      (fun r hr => (prior r).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ xp hr) hδ))
    have gain := increment (size s) h.rate hδ wide m low top step
    have slack := mul_le_mul_of_nonneg_right ha (sq_nonneg ((size s : ℕ) : ℝ))
    have Lp : 0 < (L : ℝ) :=
      lt_of_lt_of_le (by have := h.rate; positivity) wide
    have pos : 0 < ((L*M : ℕ) : ℝ) := by rw [Nat.cast_mul]; positivity
    have est : E (t+i+1) s - E (t+i) s ≤ δ*y^size s - δ*x^size s := by
      apply le_of_mul_le_mul_left _ pos
      linarith only [now,gain,slack]
    change E (t+i+1) s ≤ δ*y^size s
    have h₀ : E (t+i) s ≤ δ*x^size s := prior s
    linarith only [est,h₀]

end Growth
end Cut.Pick
