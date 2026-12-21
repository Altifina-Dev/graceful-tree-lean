import Cut.MixWeightSpacing

/-! Initial tolerances only involve the opening and the raw
combinatorial counts. A later threshold accounts for the bounded
component size in the internal collision test. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


variable {H R : ℤ} {u G b : ℕ} {ε : ℝ} {labels bills : Finset ℤ}

namespace Spacing
variable (s : Spacing labels bills H R u G b ε)
include s

theorem short : 12*R ≤ H := by
  have t := mul_le_mul_of_nonneg_right s.tiny
    (Int.cast_nonneg (R := ℝ) |>.mpr s.positive.le)
  have f : 12*(R : ℝ) ≤ H := by linarith [s.radius.trans s.cut,Int.cast_nonneg (R := ℝ) |>.mpr s.positive.le]
  exact_mod_cast f

theorem sparse : 24*(labels.card + 4*bills.card + 6 : ℕ) ≤ H := by
  have t := mul_le_mul_of_nonneg_right s.tiny
    (Int.cast_nonneg (R := ℝ) |>.mpr s.positive.le)
  have f : (24 : ℝ)*(labels.card + 4*bills.card + 6) ≤ H := by
    linarith only [s.total,s.burden.trans s.cut,t,Nat.cast_le (α := ℝ) |>.mpr s.cost,
      Int.cast_nonneg (R := ℝ) |>.mpr s.positive.le,Nat.cast_nonneg (α := ℝ) b]
  exact_mod_cast f

def fixed {path : Bool}
    (avoid : path = true → ∀ a : ℤ, 45*(H-1) ≤ 100*a → 100*a ≤ 55*(H-1) → a ∉ labels) :
    Fixed H R path := ⟨labels,bills,avoid,s.short,s.sparse⟩

end Spacing

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

structure Precision (ε : ℝ) (u : ℕ) : Prop where
  pos : 0 < ε
  tiny : 30000*ε ≤ 1
  room : (u : ℤ) ≤ P.d.H
  radius : (P.d.R : ℝ) ≤ ε*u
  small : P.ω ≤ ε
  resolution : 2+8*P.d.p.T.factor ≤ ε*span P.d.R
  vertices : (Fintype.card V : ℝ) ≤ (1+ε)*P.d.H
  edges : (1-ε)*P.d.H ≤ (P.s.card : ℝ) ∧ (P.s.card : ℝ) ≤ (1+ε)*P.d.H
  labels : (P.fixed.labels.card : ℝ) ≤ 17*(ε*P.d.H)
  bills : (P.fixed.bills.card : ℝ)+16 ≤ ε*u
  strips : ∀ j : ℕ, u ≤ j → ((P.strip j).card : ℝ) ≤ 34*(ε*j)

def pairFactor (c : ℝ) := 16 * (36*(12*c)^4)

structure Accurate (ε : ℝ) (u k : ℕ) (c : ℝ) : Prop extends P.Precision ε u where
  rate : Rate P.d P.D (Fintype.card W) c
  size : P.Bounded k
  screen : ((k : ℝ)^2 + (k : ℝ)^2)*pairFactor c ≤ ε*u

theorem precision (s : Spacing P.fixed.labels P.fixed.bills P.d.H P.d.R u G b ε)
    (small : P.ω ≤ ε) (resolution : 2+8*P.d.p.T.factor ≤ ε*span P.d.R)
    (vertices : (Fintype.card V : ℝ) ≤ (1+ε)*P.d.H)
    (edges : (1-ε)*P.d.H ≤ (P.s.card : ℝ) ∧ (P.s.card : ℝ) ≤ (1+ε)*P.d.H) :
    P.Precision ε u := by
  refine ⟨s.pos,s.tiny,s.room,s.radius,small,resolution,vertices,edges,s.total,?_,
    fun _ h => s.ends h⟩
  exact (add_le_add (Nat.cast_le.mpr s.cost) le_rfl).trans s.burden

#print axioms precision
#print axioms Spacing.fixed
end Plan

end Cut.MixWeight
