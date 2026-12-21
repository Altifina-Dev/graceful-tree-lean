import Cut.MixWeightNoise

/-!
Pointwise estimates for an arbitrary finite collection of edges.
The atom bound A and the site displacement bound are per edge.
The cumulative error E applies to the whole collection.
-/

noncomputable section
namespace Cut.MixWeight
open Finset

def Small (R : ℤ) (ω : ℝ) (q : Option ℤ) :=
  ∀ a, q = some a → 0 ≤ a ∧ (a : ℝ) ≤ ω*span R

variable {I : Type*} {H R j : ℤ} {β E A ω : ℝ} {m : ℤ → ℝ} {q : Option ℤ}

private theorem contact_error (r : 0 ≤ R) (a : 0 ≤ A) (b : Point H m A)
    {k : ℤ} (lo : 0 ≤ k) (hi : (k : ℝ) ≤ ω*span R) (j : ℤ) :
    |shifted H R m (j+k) - shifted H R m j| ≤ ω*A := by
  apply (b.shift_error a r lo j).trans
  rw [div_le_iff₀ (span_pos r)]
  exact (mul_le_mul_of_nonneg_right hi a).trans (le_of_eq (by ring))

theorem Point.recorded_bounds (b : Point H m A) (a : 0 ≤ A) (r : 0 ≤ R)
    (q : Option ℤ) (j : ℤ) : 0 ≤ recorded H R m q j ∧ recorded H R m q j ≤ 2*A := by
  cases q with
  | none =>
    have := b.shifted_bounds a r j
    have := b.shifted_bounds a r (-j)
    simp only [recorded,folded]
    constructor <;> linarith
  | some k =>
    have := b.shifted_bounds a r (j+k)
    exact ⟨this.1,this.2.trans (by linarith)⟩

theorem Point.recorded_le (b : Point H m A) (a : 0 ≤ A) (r : 0 ≤ R) (w : 0 ≤ ω)
    (k : Small R ω q) (j : ℤ) :
    recorded H R m q j ≤ folded H R m j + ω*A := by
  cases q with
  | none => exact le_add_of_nonneg_right (mul_nonneg w a)
  | some z =>
    obtain ⟨lo,hi⟩ := k z rfl
    have := (abs_le.mp (contact_error r a b lo hi j)).2
    have := (b.shifted_bounds a r (-j)).1
    simp only [recorded,folded]
    linarith

theorem Point.recorded_middle (b : Point H m A) (a : 0 ≤ A) (r : 0 ≤ R) (w : 0 ≤ ω)
    (k : Small R ω q) (far : R < j) :
    |recorded H R m q j - folded H R m j| ≤ ω*A := by
  cases q with
  | none =>
    rw [recorded,sub_self,abs_zero]
    exact mul_nonneg w a
  | some z =>
    obtain ⟨lo,hi⟩ := k z rfl
    rw [recorded,folded,negative_zero far,add_zero]
    exact contact_error r a b lo hi _

theorem smooth (s : Finset I) (m : I → ℤ → ℝ) (q : I → Option ℤ)
    (h : 0 ≤ H) (r : 0 ≤ R) (a : 0 ≤ A) (w : 0 ≤ ω) (b : 0 ≤ β)
    (u : Uniform H (fun x => ∑ i ∈ s, m i x) β E)
    (p : ∀ i ∈ s, Point H (m i) A) (k : ∀ i ∈ s, Small R ω (q i)) :
    (∀ i ∈ s, ∀ j, 0 ≤ recorded H R (m i) (q i) j ∧ recorded H R (m i) (q i) j ≤ 2*A) ∧
    (∀ j, (∑ i ∈ s, recorded H R (m i) (q i) j) ≤ β + (β+4*E)/span R + s.card*(ω*A)) ∧
    ∀ j, R < j → j+R < H →
      |(∑ i ∈ s, recorded H R (m i) (q i) j) - β| ≤ 2*E/span R + s.card*(ω*A) := by
  refine ⟨fun i hi => (p i hi).recorded_bounds a r _,?_,?_⟩
  · intro j
    have g := sum_le_sum (s := s) (fun i hi => (p i hi).recorded_le a r w (k i hi) j)
    rw [sum_add_distrib,← folded_sum,sum_const,nsmul_eq_mul] at g
    exact g.trans (add_le_add (u.upper b h r j) le_rfl)
  intro j lo hi
  have g := sum_le_card_nsmul s _ (ω*A)
    (fun i hi => (p i hi).recorded_middle a r w (k i hi) lo)
  have f := (abs_sum_le_sum_abs _ _).trans g
  rw [nsmul_eq_mul,sum_sub_distrib,← folded_sum] at f
  have e := u.middle r lo hi
  rw [abs_le] at f e ⊢
  constructor <;> linarith

#print axioms smooth

end Cut.MixWeight
