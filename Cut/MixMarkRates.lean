import Cut.MixMarkPrice

/-!
Select the rate for intact rows first. The smaller rate of
individual offers can be chosen later without disturbing any
of the pointwise upper bounds.
-/

namespace Cut.MixMark
open MixWeight MixMenu
open scoped Classical
noncomputable section

def amplitude (r t : ℕ) (ξ : ℝ) :=
  min (1 / (degree (width r):ℝ)^width r)
    (min (ξ/(2*((width r:ℝ)+1))) (1/(2*(expense r t+1))))

variable {r t : ℕ} {ξ ψ : ℝ}

theorem expense_pos (r t : ℕ) : 0 ≤ expense r t := by unfold expense; positivity

theorem ample (r t : ℕ) (h : 0 < ξ) : 0 < amplitude r t ξ := by
  have := expense_pos r t
  unfold amplitude degree
  positivity

def rates (h : 0 < ψ) (s : ψ ≤ amplitude r t ξ) : Rates (width r) where
  θ := amplitude r t ξ
  ψ := ψ
  pos := h
  order := s
  small := (le_div_iff₀ (by unfold degree; positivity)).mp (min_le_left _ _)

theorem thin (h : 0 < ψ) (s : ψ ≤ amplitude r t ξ) :
    (amplitude r t ξ + ψ)*(width r:ℝ) ≤ ξ ∧
    (amplitude r t ξ + ψ)*expense r t ≤ 1 := by
  have pos := h.trans_le s
  have cost := expense_pos r t
  have a : amplitude r t ξ ≤ ξ/(2*((width r:ℝ)+1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have b : amplitude r t ξ ≤ 1/(2*(expense r t+1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have both (v : ℝ) (p : 0 ≤ v) :
      (amplitude r t ξ + ψ)*v ≤ amplitude r t ξ*(2*(v+1)) := by
    nlinarith [mul_le_mul_of_nonneg_right s p]
  exact ⟨(both _ (by positivity)).trans ((le_div_iff₀ (by positivity)).mp a),
    (both _ cost).trans ((le_div_iff₀ (by positivity)).mp b)⟩

theorem ready {M K : ℤ} {path : Bool} (p : Library path M K r)
    (h : 0 < ψ) (s : ψ ≤ amplitude r t ξ) (d : Draw) (e : d.H = M+1)
    (lo : 12 ≤ d.R) (hi : d.R < d.H) {n : ℕ} (many : M+1 ≤ (t:ℤ)*n) :
    ∃ z, Nonempty (Correction d (MixDiffuse.reserve p.pool.store
      (amplitude r t ξ+ψ) z) n) := by
  have pos := add_nonneg (h.le.trans s) h.le
  obtain ⟨B,hB,cost,bound⟩ := price path p.scale many pos (thin h s).2
  obtain ⟨z,ok⟩ := p.weight (rates h s) hB cost
  have np : 0 < n := by
    by_contra! a
    rw [show n = 0 by omega,Nat.cast_zero,mul_zero] at many
    omega
  refine ⟨z,⟨⟨131072*B,?_,lo,hi,np,?_⟩⟩⟩
  · rw [e]
    exact ok
  rw [e]
  exact bound

#print axioms ready

end
end Cut.MixMark
