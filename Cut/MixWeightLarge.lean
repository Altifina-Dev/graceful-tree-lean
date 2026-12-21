import Cut.MixWeightChoices

/-! A single lower bound on M suffices for the rounded number
of windows, the smoothing radius and the internal collision test.
The two tree-dependent quantities are the largest local site label
and the burden of the fixed opening. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


variable {M q k u G b : ℕ} {Y : ℤ} {ε τ ω : ℝ}

structure Large (M k u : ℕ) (ε τ ω : ℝ) : Prop where
  many : 2 ≤ τ*(M+1)
  depth : 3202 ≤ ε*ω*(M+1)
  screen : ((k : ℝ)^2 + (k : ℝ)^2)*Plan.pairFactor (constant (τ/2) ω) ≤ ε*u

theorem large (q k : ℕ) (p : 0 < ε) (w : 0 < τ) (h : 0 < ω) :
    ∃ m : ℕ, ∀ M u : ℕ, m ≤ M → M+1 ≤ q*u → Large M k u ε τ ω := by
  let c := ((k : ℝ)^2 + (k : ℝ)^2)*Plan.pairFactor (constant (τ/2) ω)
  obtain ⟨m,hm⟩ := exists_nat_gt (max (2/τ) (max (3202/(ε*ω)) (c*q/ε)))
  refine ⟨m,?_⟩
  intro M u big cut
  have n : (m : ℝ) ≤ (M : ℝ)+1 :=
    (Nat.cast_le.mpr big).trans (le_add_of_nonneg_right zero_le_one)
  have f := hm.le.trans n
  obtain ⟨a,g⟩ := max_le_iff.mp f
  obtain ⟨e,j⟩ := max_le_iff.mp g
  have s : (M : ℝ)+1 ≤ q*(u : ℝ) := by exact_mod_cast cut
  refine ⟨?_,?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ w).mp a
  · rw [mul_comm]
    exact (div_le_iff₀ (mul_pos p h)).mp e
  have qp : 0 < (q : ℝ) := by
    have x : 0 < q := Nat.pos_of_ne_zero (fun e => by rw [e,zero_mul] at cut; omega)
    exact_mod_cast x
  apply le_of_mul_le_mul_right _ qp
  change c*q ≤ _
  linarith only [(div_le_iff₀ p).mp j,mul_le_mul_of_nonneg_right s p.le]

theorem site_threshold (h : 0 < ω) :
    ∃ t : ℕ, 0 < t ∧ ∀ M N Y : ℕ, N ≤ 2*M → t*Y ≤ N → (Y : ℝ) ≤ ω^2*(M+1) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (2/ω^2)
  have f : 2 ≤ (t : ℝ)*ω^2 := (div_le_iff₀ (by positivity)).mp ht.le
  have g : 0 < (t : ℝ) := lt_trans (by positivity) ht
  refine ⟨t,Nat.cast_pos.mp g,?_⟩
  intro M N Y bound small
  have u : (t : ℝ)*Y ≤ 2*M := by exact_mod_cast small.trans bound
  apply le_of_mul_le_mul_left _ g
  linarith only [u,mul_le_mul_of_nonneg_right f (Nat.cast_nonneg M),f]

namespace Large
variable (h : Large M k u ε τ ω)
include h

theorem offset (tiny : 30000*ε ≤ 1) (w : 0 < ω)
    (small : ω ≤ ε) (space : 2*ω*q ≤ ε) (cut : M+1 ≤ q*u) (room : u ≤ M)
    (site : (Y : ℝ) ≤ ω^2*(M+1)) : Radius (M+1) Y u ε ω := by
  have f : (M : ℝ)+1 ≤ q*(u : ℝ) := by exact_mod_cast cut
  refine ⟨by omega,by linarith only [tiny],w,small,by omega,?_,?_,?_⟩
  · push_cast
    linarith only [mul_le_mul_of_nonneg_left f w.le,
      mul_le_mul_of_nonneg_right space (Nat.cast_nonneg u)]
  · push_cast
    exact site
  push_cast
  exact h.depth

theorem burden (tiny : 30000*ε ≤ 1) (w : 0 < ω)
    (space : 2*ω*q ≤ ε) (cut : M+1 ≤ q*u) (low : (b : ℝ) ≤ ω*(M+1)) :
    (b : ℝ)+16 ≤ ε*u := by
  have g : ε ≤ 1 := by linarith only [tiny]
  have z : 3202 ≤ ω*(M+1) :=
    h.depth.trans (by rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) g)
  have f : (M : ℝ)+1 ≤ q*(u : ℝ) := by exact_mod_cast cut
  linarith only [low,z,mul_le_mul_of_nonneg_left f w.le,
    mul_le_mul_of_nonneg_right space (Nat.cast_nonneg u)]

theorem windows :
    τ/2*((M : ℤ)+1 : ℤ) ≤ (windowCount (M+1) τ : ℝ) ∧
    (windowCount (M+1) τ : ℝ) ≤ τ*((M : ℤ)+1 : ℤ) :=
  window_count (by push_cast; exact h.many)

#print axioms offset
#print axioms burden
#print axioms windows
end Large

end Cut.MixWeight
