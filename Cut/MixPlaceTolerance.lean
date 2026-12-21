import Cut.MixPlaceUniform
import Cut.MixCloseComplete

/-!
The accuracy of the counters can be chosen once the opening
fraction and the exceptional degree bound have been fixed.
The common size threshold then absorbs the full cost of grouping.
-/

namespace Cut.MixPlace
open MixWeight MixClose MixRepair MixMark MixMenu Finset
open scoped Classical
noncomputable section

universe u j c w

variable {r d q M S G B b u Δ n l : ℕ} {c : Rates (width r)} {δ : ℝ}

theorem precision (a : Accuracy c d δ) (q Δ : ℕ) :
    ∃ err : ℝ, 0 < err ∧ 4*err*q ≤ δ/2 ∧ err ≤ late Δ c.ψ δ ∧ err ≤ MixMark.fraction r c.θ := by
  let err := min (δ/(8*(q:ℝ)+8)) (late Δ c.ψ δ)
  have := a.pos
  have positive : 0 < err :=
    lt_min (by positivity) (late_pos Δ c.pos a.pos)
  have low : err ≤ late Δ c.ψ δ := min_le_right _ _
  have small := (le_div_iff₀ (by positivity : 0 < 8*(q:ℝ)+8)).mp
    (show err ≤ δ/(8*(q:ℝ)+8) from min_le_left _ _)
  have e : err ≤ δ := low.trans (min_le_left _ _)
  exact ⟨err,positive,by linarith only [small,positive],low,by linarith only [a.edit,e,this]⟩

theorem tolerance {err : ℝ} (pos : 0 < err) (eps : 4*err*q ≤ δ/2)
    (test : err ≤ late Δ c.ψ δ) (cut : M ≤ q*u)
    (h : Limits M S G B b u d Δ n l 0 c.ψ δ 0) :
    Limits M S G B b u d Δ n l 0 c.ψ δ (err*M) := by
  have le : (M : ℝ) ≤ q*(u : ℝ) := by exact_mod_cast cut
  refine { h with test := mul_le_mul_of_nonneg_right test (Nat.cast_nonneg _), err := ?_ }
  linarith only [mul_le_mul_of_nonneg_left le pos.le, mul_nonneg pos.le (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_right eps (Nat.cast_nonneg u)]

theorem reserve_extent (a : Accuracy c d δ) (h : Limits M S G B b u d Δ n l 0 c.ψ δ 0) :
    1 ≤ MixMark.fraction r c.θ*M := by
  linarith only [h.pivot,Nat.cast_nonneg (α := ℝ) d,
    mul_le_mul_of_nonneg_right a.edit (Nat.cast_nonneg M)]

#print axioms tolerance

end
end Cut.MixPlace
