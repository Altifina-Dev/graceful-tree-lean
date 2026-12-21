import Cut.ManyProduct
import Cut.ManyPlan
import Cut.ManyWidth
import Cut.ManyBudget

/-! Counting admissible permutations of odd width.

Split each index into a high digit in a fixed interval and a low
digit in a growing interval. Most high rows support independent
choices of low digit matchings, counted by sampling and selection.
The sparse reserved rows and the central block absorb all omissions
without changing any of those choices. Four factors of 1−τ pay for
the ordinary high rows, rounding the width, the low digit count and
the change of logarithm. -/

namespace Cut.Many
open Finset Tiles

theorem leading {b h D m r : ℕ} {R S : List Row} {ε τ : ℝ} (t : τ ≤ 1) (e : 4*τ ≤ ε)
    (p : Plan b h D τ R S) (w : Width m b r τ) :
    (1-ε)*size m*Real.log (size m) ≤ S.length*((1-τ)*size r*Real.log (size r)) := by
  have sm : 0 ≤ 1-τ := sub_nonneg.mpr t
  have lp (u) : 0 ≤ Real.log (size u) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ size u from size_pos _))
  have four : 1-ε ≤ (1-τ)^4 := by
    nlinarith [mul_nonneg (sq_nonneg τ) (show 0 ≤ (τ-2)^2+2 by positivity)]
  have l := lp m
  have k := lp r
  calc
    _ ≤ (1-τ)^4*size m*Real.log (size m) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right four (Nat.cast_nonneg _)) l
    _ = (1-τ)^2*((1-τ)*size m)*((1-τ)*Real.log (size m)) := by ring
    _ ≤ (1-τ)^2*((size b:ℝ)*size r)*Real.log (size r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left w.rows (sq_nonneg _)) w.logs
        (mul_nonneg sm l) (by positivity)
    _ = (1-τ)*size b*((1-τ)*size r*Real.log (size r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right p.bulk (by positivity)

theorem odd_count (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → Count m ((1-ε)*size m*Real.log (size m)) := by
  let τ := min (ε/4) 1
  have pos : 0 < τ := lt_min (by positivity) zero_lt_one
  have small : τ ≤ 1 := min_le_right _ _
  have bound : 4*τ ≤ ε := by have : τ ≤ ε/4 := min_le_left _ _; linarith
  obtain ⟨D,N,pd,matchIt⟩ := Fibers.interval_principle
  obtain ⟨b,h,R,S,p⟩ := plan pd matchIt τ pos
  obtain ⟨a,_,_,n,families⟩ := low_budget b τ pos small
  obtain ⟨M,choose⟩ := width b (N+n) τ pos
  refine ⟨M,?_⟩
  intro m hm
  obtain ⟨r,big,w⟩ := choose m hm
  obtain ⟨B,family,mass,holes,room⟩ := families r (by omega)
  have each (f : Row → List Row) (ok : ∀ t ∈ S, f t ∈ B) :
      ∃ Q, Full m Q ∧ fill r S f ⊆ Q :=
    extend p.grid (fun t ht => family.good _ (ok t ht)) (fun t ht => holes _ (ok t ht)) pd
      (matchIt r (by omega)) (matchIt (radius r h) (by unfold radius; omega))
      p.room p.fit w.large w.extent w.margin room
  exact (count_choices p.grid family each).lower ((leading small bound p w).trans
    (mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg _)))

end Cut.Many

namespace Cut.Exchange

theorem many_admissible (ε : ℝ) (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ p r : ℕ, p = 2*r+1 → n₀ ≤ p →
      ∃ S : Finset (ℕ → ℕ), S.Nonempty ∧ (∀ w ∈ S, Admissible p r w) ∧
        (∀ f ∈ S, ∀ g ∈ S, (∀ i < p, f i = g i) → f = g) ∧
        (1-ε)*p*Real.log p ≤ Real.log S.card := by
  obtain ⟨M,h⟩ := Many.odd_count ε he
  refine ⟨2*M+1,?_⟩
  rintro _ r rfl hr
  exact h r (by omega)

#print axioms many_admissible

end Cut.Exchange
