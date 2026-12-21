import Cut.MixWeightRadius

/-! Quantitative information needed from a regular forest. The
supplier may give the different roles the same lower count l.
The only constraint on the absolute positions of the sites is Y. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


namespace Core
variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (Q : Core V J C W path)

structure Sizes (A : Finset V) (Y : ℤ) (d k l : ℕ) : Prop where
  many : ∀ q, l ≤ Q.p.count q
  ample : l ≤ A.card
  free : ∀ x ∈ A, ∀ a, Edge.contact x a ∉ Q.s
  bias : Q.p.s ≤ d*Fintype.card W
  contacts : ∀ x a, Edge.contact x a ∈ Q.s → 0 ≤ a ∧ a ≤ Y
  parts : ∀ i, (univ.filter (fun x => Q.L.comp x = i)).card ≤ k ∧
    (Q.s.filter (fun g => Q.L.comp g.left = i)).card ≤ k

structure Ratios (H : ℤ) (d l : ℕ) (α τ ε : ℝ) : Prop where
  pos : 0 < H
  slack : 0 < α
  thin : α ≤ 1
  rate : 0 < τ
  tiny : 384*d*τ ≤ α^2
  supply : 2*α*H ≤ (l : ℝ)
  windows : τ/2*H ≤ (Fintype.card W : ℝ) ∧ (Fintype.card W : ℝ) ≤ τ*H
  vertices : (Fintype.card V : ℝ) ≤ (1+ε)*H
  edges : (1-ε)*H ≤ (Q.s.card : ℝ) ∧ (Q.s.card : ℝ) ≤ (1+ε)*H

variable {Q} {A : Finset V} {H Y : ℤ} {d k l u : ℕ} {α τ ε ω : ℝ}

theorem Sizes.plenty (s : Q.Sizes A Y d k l) (r : Q.Ratios H d l α τ ε) :
    Q.p.Plenty α := by
  apply Scheme.plenty Q.ok r.slack r.thin r.pos _ s.bias r.windows.2 r.tiny
  intro q
  apply le_trans _ (Nat.cast_le.mpr (s.many q))
  have g : 0 < (H : ℝ) := by exact_mod_cast r.pos
  linarith only [mul_pos r.slack g,r.supply]

theorem Sizes.large (s : Q.Sizes A Y d k l) (r : Q.Ratios H d l α τ ε) :
    2*α*H ≤ (A.card : ℝ) :=
  r.supply.trans (Nat.cast_le.mpr s.ample)

#print axioms Sizes.plenty
end Core

end Cut.MixWeight
