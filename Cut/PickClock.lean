import Cut.PickMean

/-!
Run the clock only up to the prescribed fraction of its length.
The predicted availability is then at least ε times its initial
value. A lower bound on the initial value is needed only for rows
of positive weight, even when some objects have zero availability.
-/

namespace Cut.Pick.Table

open Finset
open scoped Classical
noncomputable section

variable {V R : Type*} [DecidableEq V] {P : Table V R}
    {A : V → ℝ} {ε η : ℝ} {b d m stop : ℕ}

def forecast (P : Table V R) (A : V → ℝ) (m i : ℕ) (x : V) :=
  A x - (i:ℝ)/m*P.demand x

def price (P : Table V R) (q : V → ℝ) (e : R) :=
  P.w e / ∏ x ∈ P.row e, q x

private theorem reserve (sp : P.Sparse b d η) (unitA : unit A)
    (leA : ∀ x, P.demand x ≤ A x)
    (hm : 0 < m) (run : (stop:ℝ) ≤ (1-ε)*m)
    (i : ℕ) (hi : i ≤ stop) (x : V) :
    ε*A x ≤ P.forecast A m i x ∧ P.forecast A m i x ≤ 1 := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  have rel : (i:ℝ)/m ≤ 1-ε :=
    (div_le_iff₀ pos).mpr ((Nat.cast_le.mpr hi).trans run)
  have nn : 0 ≤ (i:ℝ)/m := by positivity
  unfold forecast
  constructor
  · have := mul_le_mul rel (leA x) (sp.load x).1 (nn.trans rel)
    linarith
  exact (sub_le_self _ (mul_nonneg nn (sp.load x).1)).trans (unitA x).2

private theorem reserve_rates (sp : P.Sparse b d η) (hε : 0 < ε) (hε' : ε < 1)
    {q : V → ℝ} (good : unit q)
    (lower : ∀ e ∈ P.rows, 0 < P.w e → ∀ x ∈ P.row e, ε^2 ≤ q x) :
    P.Rates q (P.price q) ((ε^2)⁻¹ ^ b) := by
  have small : ε^2 ≤ 1 := by nlinarith
  have cost (e) (he : e ∈ P.rows) (h : 0 < P.w e) :
      (ε^2)^b ≤ ∏ x ∈ P.row e, q x := by
    calc
      _ ≤ (ε^2)^(P.row e).card := pow_le_pow_of_le_one (sq_nonneg _) small (sp.width e he)
      _ = ∏ _x ∈ P.row e, ε^2 := by rw [prod_const]
      _ ≤ _ := prod_le_prod (fun _ _ => sq_nonneg _) (lower e he h)
  refine ⟨good,one_le_pow₀ ((one_le_inv₀ (by positivity)).mpr small),?_,?_,?_⟩
  · exact fun e he => div_nonneg (P.nonneg _ he) (good.prod _).1
  · intro e he
    rcases (P.nonneg _ he).eq_or_lt with z|h
    · simp [price,← z]
    rw [price,div_eq_mul_inv,mul_comm,inv_pow]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (cost e he h)) h.le
  intro e he
  rcases (P.nonneg _ he).eq_or_lt with z|h
  · simp [price,← z]
  have pos : 0 < ∏ x ∈ P.row e, q x := lt_of_lt_of_le (by positivity) (cost e he h)
  exact div_mul_cancel₀ _ pos.ne'

theorem plan_active (sp : P.Sparse b d η) (unitA : unit A)
    (leA : ∀ x, P.demand x ≤ A x)
    (floorA : ∀ e ∈ P.rows, 0 < P.w e → ∀ x ∈ P.row e, ε ≤ A x)
    (hε : 0 < ε) (hε' : ε < 1) (hm : 0 < m)
    (budget : (ε^2)⁻¹ ^ b * P.weight ≤ m) (run : (stop:ℝ) ≤ (1-ε)*m) :
    ∃ q r p, P.Plan q r p m stop ((ε^2)⁻¹ ^ b) ∧ q 0 = A := by
  let q := P.forecast A m
  let r (i : ℕ) := P.price (q i)
  have room (i : ℕ) (hi : i ≤ stop) : unit (q i) := by
    intro x
    obtain ⟨lo,up⟩ := reserve sp unitA leA hm run i hi x
    exact ⟨(mul_nonneg hε.le (unitA x).1).trans lo,up⟩
  have rate (i : ℕ) (hi : i < stop) : P.Rates (q i) (r i) ((ε^2)⁻¹ ^ b) := by
    apply reserve_rates sp hε hε' (room i hi.le)
    intro e he h x hx
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (floorA e he h x hx) hε.le).trans
      (reserve sp unitA leA hm run i hi.le x).1
  have obtainLaw (i : ℕ) : ∃ p, i < stop → P.Draw (r i) m p := by
    by_cases hi : i < stop
    · have h := rate i hi
      have total : ∑ e ∈ P.rows, r i e ≤ m := by
        apply le_trans _ budget
        rw [weight,mul_sum]
        exact sum_le_sum h.cap
      obtain ⟨p,hp⟩ := P.draw_exists _ hm h.pos total
      exact ⟨p,fun _ => hp⟩
    exact ⟨Law.point none,fun h => False.elim (hi h)⟩
  choose p hp using obtainLaw
  have one : 1 ≤ (ε^2)⁻¹ ^ b :=
    one_le_pow₀ ((one_le_inv₀ (by positivity)).mpr (by nlinarith))
  refine ⟨q,r,p,⟨one,hm,rate,room,?_,hp⟩,?_⟩
  · intro i _ x
    have pos : 0 < (m:ℝ) := by exact_mod_cast hm
    simp only [q,forecast,Nat.cast_succ]
    field_simp
    ring
  funext x
  simp [q,forecast]

theorem plan_exists (sp : P.Sparse b d η) (unitA : unit A)
    (leA : ∀ x, P.demand x ≤ A x) (floorA : ∀ x, ε ≤ A x)
    (hε : 0 < ε) (hε' : ε < 1) (hm : 0 < m)
    (budget : (ε^2)⁻¹ ^ b * P.weight ≤ m) (run : (stop:ℝ) ≤ (1-ε)*m) :
    ∃ q r p, P.Plan q r p m stop ((ε^2)⁻¹ ^ b) ∧ q 0 = A :=
  plan_active sp unitA leA (fun _ _ _ x _ => floorA x) hε hε' hm budget run

#print axioms plan_exists

end
end Cut.Pick.Table
