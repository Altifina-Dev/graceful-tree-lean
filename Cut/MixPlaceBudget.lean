import Cut.MixPlaceCoverage
import Cut.MixSelectFinite

/-!
The block width depends on the first cutoff. The later cutoff
bounds the remaining joint cost. Both choices are uniform in
the finite instance, including the tree and its priority list.
-/

namespace Cut.MixPlace
open MixWeight MixSelect Finset
open scoped Classical
noncomputable section

variable {a k q u H D b M N R : ℕ} {η ρ err δ : ℝ}

def blockWidth (a H D : ℕ) := 2*a*Roster.width H D + 1

theorem deletion_budget {X : ℕ} (ap : 0 < a) (ep : 0 < err)
    (low : M ≤ N) (high : N ≤ q*u) (scale : 12*(k:ℝ)*q ≤ δ*a)
    (eps : 4*err*q ≤ δ) (band : a*X < N) (wide : blockWidth a H D ≤ M) :
    k*((X:ℝ)+(border M (blockWidth a H D) (Roster.width H D)).card * (2:ℝ))
      + err*M ≤ δ*u/2 := by
  let Y := (border M (blockWidth a H D) (Roster.width H D)).card
  have y : a*Y ≤ M := border_small (Nat.le_succ _) wide
  have z : a*(X+Y*2) ≤ 3*(q*u) := by
    rw [Nat.mul_add,← Nat.mul_assoc]
    omega
  have m : (M : ℝ) ≤ q*(u:ℝ) := by exact_mod_cast low.trans high
  have t : (a : ℝ)*(X+(Y:ℝ)*2) ≤ 3*(q*(u:ℝ)) := by exact_mod_cast z
  have v : (k : ℝ)*(X+(Y:ℝ)*2) ≤ δ*u/4 := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ap : 0 < (a:ℝ))
    linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg u)]
  change (k:ℝ)*(X+(Y:ℝ)*2) + err*M ≤ δ*u/2
  linarith only [v,mul_le_mul_of_nonneg_left m ep.le,
    mul_le_mul_of_nonneg_right eps (Nat.cast_nonneg u)]

def threshold (ρ η : ℝ) (k b : ℕ) :=
  0 < b ∧ 88 ≤ η*b ∧ 2*(22*k+8*k*Plan.pairFactor ρ) ≤ η*b

theorem large_enough (k d D : ℕ) (ρ : ℝ) (p : 0 < η) :
    ∃ b : ℕ, D ≤ b ∧ d ≤ b ∧ threshold ρ η k b := by
  obtain ⟨x,hx⟩ := exists_nat_gt (88/η)
  obtain ⟨y,hy⟩ := exists_nat_gt (2*(22*k+8*k*Plan.pairFactor ρ)/η)
  refine ⟨D+d+x+y+1,by omega,by omega,by omega,?_,?_⟩
  · rw [mul_comm η,← div_le_iff₀ p]
    exact hx.le.trans (Nat.cast_le.mpr (by omega))
  rw [mul_comm η,← div_le_iff₀ p]
  exact hy.le.trans (Nat.cast_le.mpr (by omega))

theorem pair_budget {h : ℤ} (pos : 0 < η) (large : threshold ρ η k b)
    (big : b ≤ M) (high : N ≤ 2*M) (e : h = M+1) :
    Plan.lightThreshold ρ k (N/b) ≤ η*h := by
  have t : (b:ℝ)*(N/b : ℕ) ≤ 2*(M:ℝ) := by exact_mod_cast (Nat.mul_div_le N b).trans high
  have z : 22*((N/b : ℕ) : ℝ) ≤ η*M/2 := by
    linarith only [mul_le_mul_of_nonneg_left t pos.le,
      mul_le_mul_of_nonneg_right large.2.1 (Nat.cast_nonneg (α := ℝ) (N/b))]
  have m := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr big) pos.le
  rw [Plan.lightThreshold,e]
  push_cast
  linarith only [pos,z,m,large.2.2]

#print axioms deletion_budget
#print axioms pair_budget

end
end Cut.MixPlace
