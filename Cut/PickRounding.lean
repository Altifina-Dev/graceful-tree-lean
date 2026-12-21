import Cut.PickSetup

/-!
The menus and the proposals use separate applications of bounded
differences. The expected scores are calculated before making
either choice.
-/

namespace Cut.Pick.Table

open Finset
open scoped Classical
noncomputable section

variable {V R I O J Z : Type*} [DecidableEq V] [DecidableEq I] [Fintype I]
    {P : Table V R} {A C δ η ε U B H τ : ℝ} {b d L M stop k : ℕ}
    {p : ℕ → Law (Option R)} {q : ℕ → V → ℝ} {r : ℕ → R → ℝ}
    {u : I → Law O} {ready : (I → O) → Finset V} {indices : V → Finset I}
    {js : Finset J} {a : J → R → ℝ} {ys : Finset Z} {Y : Z → (I → O) → ℝ}

private theorem error_total {m s x y w : ℝ} (pos : 0 < m) (loss : 0 ≤ s)
    (time : s = (1-τ)*m) (le : s ≤ m) (t0 : 0 ≤ τ)
    (test : |y| ≤ A*w) (wt : 0 ≤ w) (cap : w ≤ H)
    (rate : C*A*(δ*2^b) ≤ ε) (tail : τ*A ≤ ε) (eps : 0 < ε)
    (est : |m*x - s*y| ≤ s*(C*A*(δ*2^b)*w)) :
    |x - y| ≤ 2*ε*H := by
  apply le_of_mul_le_mul_left _ pos
  have e : s*(C*A*(δ*2^b)*w) ≤ m*(ε*H) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul rate cap wt eps.le) loss).trans
      (mul_le_mul_of_nonneg_right le (mul_nonneg eps.le (wt.trans cap)))
  have f : τ*m*|y| ≤ m*(ε*H) := by
    calc
      _ ≤ τ*m*(A*w) := mul_le_mul_of_nonneg_left test (by positivity)
      _ = m*(τ*A*w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul tail cap wt eps.le) pos.le
  rw [← abs_of_pos pos,← abs_mul,abs_of_pos pos,show m*(x-y) = m*x-s*y-τ*m*y by rw [time]; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (mul_nonneg t0 pos.le)]
  linarith only [e,f,est]

theorem Plan.rounding (t : P.Plan q r p (L*M) stop C)
    (sp : P.Sparse b d η) (time : stop ≤ L*M) (init : P.Initial u ready indices (q 0))
    (cost : ∀ j ∈ js, P.Test (a j) A) (obs : Changes u ys Y A)
    (wide : 3*(C*3^b+1) ≤ (L : ℝ)) (m : 0 < M)
    (d0 : 0 ≤ δ) (d1 : δ ≤ 1) (tiny : C*d*η+1/((L*M : ℕ) : ℝ) ≤ δ^(2^L : ℕ))
    (t0 : 0 ≤ τ) (cut : (stop : ℝ) = (1-τ)*((L*M : ℕ) : ℝ))
    (wt : 0 ≤ P.weight) (cap : P.weight ≤ H)
    (rate : C*A*(δ*2^b) ≤ ε) (tail : τ*A ≤ ε)
    (hH : 1 ≤ H) (len : (Fintype.card I:ℝ) ≤ U*H) (len' : (stop:ℝ) ≤ U*H)
    (num : (js.card:ℝ) + ys.card ≤ B*H^k)
    (u0 : 0 ≤ U) (bb : 0 ≤ B) (eps : 0 < ε)
    (big : concThreshold U (menuJump b d C A) B k ε ≤ H)
    (big' : concThreshold U (jump b C A) B k ε ≤ H) :
    ∃ x ∈ (menus u).supp, ∃ y, P.Legal (ready x) y ∧
      (∀ j ∈ js, |score (a j) y - P.total (a j)| ≤ 4*ε*H) ∧
      ∀ j ∈ ys, |Y j x-(menus u).avg (Y j)| ≤ ε*H := by
  obtain ⟨x,hx,saved,done⟩ :=
    t.setup sp time init cost obs hH len num u0 bb eps big
  obtain ⟨y,legal,chosen⟩ := t.choose sp time (ready x) js a cost hH len'
    (by exact (le_add_of_nonneg_right (Nat.cast_nonneg ys.card)).trans num) u0 bb eps big'
  refine ⟨x,hx,y,legal,?_,done⟩
  intro j hj
  let g := P.predict p stop (a j) 0 (ready x,[])
  let e := (P.run (firstLaw R u ready) p stop).avg (score (a j))
  have start := menus_alive u P indices ready (q 0) init.localTest init.near init.chance
  have zero : (firstLaw R u ready).avg (score (a j)) = 0 := by
    simp [firstLaw,score]
  have estimate := t.mean sp wide m time d0 d1 tiny start zero (cost j hj)
  have bound : |e - P.total (a j)| ≤ 2*ε*H :=
    error_total (by exact_mod_cast t.pos) (Nat.cast_nonneg stop) cut (by exact_mod_cast time)
      t0 (cost j hj).total_bound wt cap rate tail eps estimate
  have first : |score (a j) y - e| ≤ ε*H + ε*H :=
    (abs_sub_le _ g _).trans (add_le_add (chosen j hj) (saved j hj))
  exact ((abs_sub_le _ e _).trans (add_le_add first bound)).trans_eq (by ring)

#print axioms Plan.rounding

end
end Cut.Pick.Table
