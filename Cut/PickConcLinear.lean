import Cut.PickConcPower

/-!
For any positive error fraction an explicit threshold suffices.
-/

namespace Cut.Pick

open Finset
noncomputable section

open Real

def concRate (U C B : ℝ) (k : ℕ) := U*C^2+((4*k+1:ℕ):ℝ)*(2*B+1)

def concThreshold (U C B : ℝ) (k : ℕ) (ε : ℝ) := (concRate U C B k / ε)^4

variable {k : ℕ} {B H U ε : ℝ}

variable {A J : Type*} {m : ℕ} {r C M : ℝ} (p : ℕ → A → Law A)
    (s : Finset J) (valid : ℕ → A → Prop) (f : ℕ → A → J → ℝ) (x₀ : A)
    (start : valid 0 x₀)
    (keep : ∀ i < m, ∀ x, valid i x → ∀ y ∈ (p i x).supp, valid (i+1) y)
    (mean : ∀ i < m, ∀ x, valid i x → ∀ j ∈ s,
      (p i x).avg (fun y => f (i+1) y j) = f i x j)
    (jump : ∀ i < m, ∀ x, valid i x → ∀ y ∈ (p i x).supp,
      ∀ j ∈ s, |f (i+1) y j - f i x j| ≤ C)

include start keep mean jump

theorem concentrate_linear (hH : 1 ≤ H) (len : (m:ℝ) ≤ U*H)
    (num : (s.card:ℝ) ≤ B*H^k) (u : 0 ≤ U) (b : 0 ≤ B)
    (eps : 0 < ε) (big : concThreshold U C B k ε ≤ H) :
    ∃ y, valid m y ∧ ∀ j ∈ s, |f m y j - f 0 x₀ j| ≤ ε*H := by
  let t := H.sqrt.sqrt
  have pos : 0 < H := by linarith
  have ht : 1 ≤ t := one_le_sqrt.mpr (one_le_sqrt.mpr hH)
  have ht₀ : 0 ≤ t := sqrt_nonneg _
  have hs : t^2 = H.sqrt := sq_sqrt (sqrt_nonneg _)
  have ht4 : t^4 = H := by rw [show (4:ℕ) = 2*2 from rfl,pow_mul t,hs,sq_sqrt pos.le]
  have he : concRate U C B k ≤ t*ε := by
    apply (div_le_iff₀ eps).mp
    by_contra! h
    have := pow_lt_pow_left₀ h ht₀ (show (4:ℕ) ≠ 0 from by decide)
    exact (not_lt_of_ge big) (ht4 ▸ this)
  obtain ⟨y,hy,h⟩ := concentrate_power p s valid f x₀ start keep mean jump
    pos len num b ht ht4.ge
  refine ⟨y,hy,fun j hj => (h j hj).trans ?_⟩
  calc
    _ ≤ concRate U C B k * t * H.sqrt := by
      apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
      unfold concRate
      linarith only [le_mul_of_one_le_right (mul_nonneg u (sq_nonneg C)) ht]
    _ ≤ t*ε*t*H.sqrt :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he ht₀) (sqrt_nonneg _)
    _ = ε*H := by
      rw [show t*ε*t = ε*t^2 by ring,hs,mul_assoc,mul_self_sqrt pos.le]

#check concentrate_linear
#print axioms concentrate_linear

end
end Cut.Pick
