import Cut.PickConcExp

/-!
Choose successive states by the method of conditional expectations.
The validity predicate may record the entire history. In particular
the terminal state can be required to be reachable from the initial
state, without an ambient probability space.
-/

namespace Cut.Pick

open Finset
noncomputable section

open Real

variable {A J : Type*} {m : ℕ} {r C M : ℝ} (p : ℕ → A → Law A)
    (s : Finset J) (valid : ℕ → A → Prop) (f : ℕ → A → J → ℝ) (x₀ : A)
    (start : valid 0 x₀)
    (keep : ∀ i < m, ∀ x, valid i x → ∀ y ∈ (p i x).supp, valid (i+1) y)
    (mean : ∀ i < m, ∀ x, valid i x → ∀ j ∈ s,
      (p i x).avg (fun y => f (i+1) y j) = f i x j)
    (jump : ∀ i < m, ∀ x, valid i x → ∀ y ∈ (p i x).supp,
      ∀ j ∈ s, |f (i+1) y j - f i x j| ≤ C)

include start keep mean jump

theorem concentrate (hr : 0 < r) (cap : 2*(s.card:ℝ) ≤ exp M) :
    ∃ y, valid m y ∧
      ∀ j ∈ s, |f m y j - f 0 x₀ j| ≤ ((m:ℝ)*(r*C)^2+M)/r := by
  let L (i : ℕ) (x : A) (j : J) := lights r (f i x j) (f 0 x₀ j)
  let W (i : ℕ) (x : A) := ∑ j ∈ s, L i x j
  have step (i : ℕ) (hi : i < m) (x : A) (hx : valid i x) :
      (p i x).avg (W (i+1)) ≤ exp ((r*C)^2)*W i x := by
    unfold W
    rw [Law.avg_sum,mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact Law.avg_lights (mean i hi x hx j hj)
      (fun a ha => jump i hi x hx a ha j hj) r (f 0 x₀ j)
  have run (i : ℕ) (hi : i ≤ m) : ∃ y, valid i y ∧ W i y ≤ exp ((i:ℝ)*(r*C)^2+M) := by
    induction i with
    | zero =>
      refine ⟨x₀,start,?_⟩
      simpa [W,L,lights,two_mul] using cap
    | succ i ih =>
      have lt : i < m := hi
      obtain ⟨x,hx,hb⟩ := ih lt.le
      obtain ⟨y,hy,cost⟩ := (p i x).exists_le_avg (W (i+1))
      refine ⟨y,keep i lt x hx y hy,?_⟩
      apply (cost.trans (step i lt x hx)).trans
      apply (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans_eq
      rw [← exp_add,Nat.cast_succ]
      congr 1
      ring
  obtain ⟨y,hy,bound⟩ := run m le_rfl
  refine ⟨y,hy,?_⟩
  intro j hj
  rw [le_div_iff₀ hr,mul_comm _ r,← exp_le_exp]
  exact (lights_abs _ _ _).trans ((single_le_sum
    (f := L m y) (fun _ _ => (lights_pos _ _ _).le) hj).trans bound)

#check concentrate
#print axioms concentrate

end
end Cut.Pick
