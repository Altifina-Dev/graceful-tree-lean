import Cut.MixWeightUniform

/-! The contact slack α is also a lower bound for each of the
four fractions available for exchange. The choice of window
fraction depends only on that supply and a fixed degree bound. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


namespace Scheme
variable {p : Scheme} {α τ : ℝ} {H : ℤ}

structure Plenty (p : Scheme) (α : ℝ) : Prop where
  ok : p.T.Valid
  pos : 0 < α
  small : α ≤ 1
  many : ∀ q, 0 < p.count q
  room : ∀ q, 384*p.s ≤ α*p.count q

namespace Plenty
variable (a : p.Plenty α)
include a

theorem bound (q : Role) : 0 ≤ p.amount q.1 ∧ p.amount q.1 ≤ 6*p.s := by
  obtain ⟨i,j⟩ := Case.nonneg a.ok p.s
  obtain ⟨u,v⟩ := Case.uniform_mass a.ok p.s
  rw [amount]
  split
  · exact ⟨j,v⟩
  exact ⟨i,u⟩

theorem fits (q : Role) : Fits (p.amount q.1) (p.count q) := by
  have t := (a.room q).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) a.small)
  exact ⟨(a.bound q).1,a.many q,by
    linarith only [t,(a.bound q).2,Nat.cast_nonneg (α := ℝ) p.s]⟩

theorem valid : p.Valid :=
  ⟨a.ok,a.fits (false,false),a.fits (false,true),a.fits (true,false),a.fits (true,true)⟩

theorem label_rate (q : Option Role) : 8*p.labelRate q ≤ α/8 := by
  cases q with
  | none => rw [labelRate]; linarith only [a.pos]
  | some q =>
    have t : 0 < (p.count q : ℝ) := by exact_mod_cast a.many q
    rw [labelRate,rate,intensity,← mul_div_assoc,div_le_iff₀ t]
    linarith only [a.room q,(a.bound q).2]

end Plenty

theorem plenty (valid : p.T.Valid) (pos : 0 < α) (small : α ≤ 1) (h : 0 < H)
    (many : ∀ q, α*H ≤ (p.count q : ℝ))
    {d n : ℕ} (bias : p.s ≤ d*n) (windows : (n : ℝ) ≤ τ*H)
    (tiny : 384*d*τ ≤ α^2) : p.Plenty α := by
  have hh : 0 < (H : ℝ) := by exact_mod_cast h
  refine ⟨valid,pos,small,?_,?_⟩
  · intro q
    exact Nat.cast_pos.mp ((mul_pos pos hh).trans_le (many q))
  intro q
  apply le_trans _ (mul_le_mul_of_nonneg_left (many q) pos.le)
  have f := Nat.cast_le (α := ℝ) |>.mpr bias
  rw [Nat.cast_mul] at f
  linarith only [f,mul_le_mul_of_nonneg_left windows (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_right tiny hh.le]

#print axioms Plenty.valid
#print axioms Plenty.label_rate
#print axioms plenty
end Scheme

end Cut.MixWeight
