import Cut.MixWeightOpening
import Mathlib.Data.Real.Archimedean

/-! Rounding the radius up and the number of windows down.
Only the factor two in each of these estimates is used later. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


def radius (H : ℤ) (ω : ℝ) := ⌈ω*H⌉
def windowCount (H : ℤ) (τ : ℝ) := ⌊τ*H⌋₊

variable {H Y : ℤ} {u : ℕ} {ε ω τ : ℝ}

theorem window_count (large : 2 ≤ τ*H) :
    τ/2*H ≤ (windowCount H τ : ℝ) ∧ (windowCount H τ : ℝ) ≤ τ*H := by
  refine ⟨?_,Nat.floor_le (by linarith only [large])⟩
  unfold windowCount
  linarith only [large,Nat.lt_floor_add_one (τ*H)]

structure Radius (H Y : ℤ) (u : ℕ) (ε ω : ℝ) : Prop where
  positive : 0 < H
  tiny : ε ≤ 1
  pos : 0 < ω
  small : ω ≤ ε
  room : u ≤ H
  cut : 2*ω*H ≤ ε*u
  site : (Y : ℝ) ≤ ω^2*H
  large : 3202 ≤ ε*ω*H

namespace Radius
variable (h : Radius H Y u ε ω)
include h

theorem large' : 3202 ≤ ω*H := by
  have := h.positive
  have := h.pos
  exact h.large.trans (by rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) h.tiny)

theorem enough : 12 ≤ radius H ω := by
  have t : 12 ≤ (radius H ω : ℝ) :=
    (by linarith only [h.large'] : 12 ≤ ω*H).trans (Int.le_ceil _)
  exact_mod_cast t

theorem bound : (radius H ω : ℝ) ≤ ε*u := by
  unfold radius
  linarith only [h.cut,h.large',Int.ceil_lt_add_one (ω*H)]

theorem resolution : 3202 ≤ ε*span (radius H ω) := by
  have t := mul_le_mul_of_nonneg_left (Int.le_ceil (ω*H)) (h.pos.le.trans h.small)
  unfold span radius
  linarith only [t,h.large,h.small,h.pos]

theorem near : (Y : ℝ) ≤ ω*(radius H ω : ℝ) := by
  unfold radius
  linarith only [h.site,mul_le_mul_of_nonneg_left (Int.le_ceil (ω*H)) h.pos.le]

#print axioms enough
#print axioms bound
#print axioms resolution
#print axioms near
end Radius

end Cut.MixWeight
