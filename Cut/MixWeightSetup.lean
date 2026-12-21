import Cut.MixWeightSizes

/-! All numerical prerequisites before choosing the light-pair
tolerance. Construct the actual plan from the core, the opening
and the signed reserve table. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


namespace Core
variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (Q : Core V J C W path)

structure Setup (A : Finset V) (H Y : ℤ) (d k l u G b : ℕ) (α τ ε ω γ : ℝ)
    (labels bills : Finset ℤ) (D : Reserve path) : Prop where
  sizes : Q.Sizes A Y d k l
  ratios : Q.Ratios H d l α τ ε
  offset : Radius H Y u ε ω
  spacing : Spacing labels bills H (radius H ω) u G b ε
  central : path = true → ∀ a : ℤ, 45*(H-1) ≤ 100*a → 100*a ≤ 55*(H-1) → a ∉ labels
  valid : D.Valid H (γ/((H : ℝ)-1)^(arity path-1))
  nonneg : 0 ≤ γ
  small : 60000*γ ≤ τ
  marks : ∀ a, D.mark a ≤ 1

variable {Q} {A : Finset V} {H Y : ℤ} {d k l u : ℕ} {α τ ε ω : ℝ}
variable {G b : ℕ} {γ : ℝ} {labels bills : Finset ℤ} {D : Reserve path}

namespace Setup
variable (h : Q.Setup A H Y d k l u G b α τ ε ω γ labels bills D)

def build : Plan V J C W path :=
  Q.plan h.ratios.pos (by have := h.offset.enough; omega : 0 ≤ radius H ω)
    (h.sizes.plenty h.ratios).valid h.offset.pos.le (h.offset.small.trans h.offset.tiny)
    (Q.near h.sizes.contacts h.offset.near)
    (standard_correction (d := Q.draw h.ratios.pos
      (by have := h.offset.enough; omega : 0 ≤ radius H ω)
      (h.sizes.plenty h.ratios).valid) h.valid h.offset.enough
      (show radius H ω < H by
        have := h.spacing.short
        have := h.offset.enough
        omega)
      h.ratios.windows.1 (half_pos h.ratios.rate) h.nonneg (by linarith only [h.small]))
    (h.spacing.fixed h.central)

theorem precise : h.build.Precision ε u :=
  h.build.precision h.spacing h.offset.small (Case.resolution Q.ok h.offset.resolution)
    h.ratios.vertices h.ratios.edges

theorem standard : Rate h.build.d h.build.D (Fintype.card W) (constant (τ/2) ω) :=
  standard_rate (half_pos h.ratios.rate) h.offset.pos h.ratios.windows.1 (Int.le_ceil _) h.marks

theorem accurate
    (screen : ((k : ℝ)^2 + (k : ℝ)^2)*Plan.pairFactor (constant (τ/2) ω) ≤ ε*u) :
    h.build.Accurate ε u k (constant (τ/2) ω) :=
  ⟨h.precise,h.standard,h.sizes.parts,screen⟩

#print axioms build
#print axioms accurate
end Setup
end Core

end Cut.MixWeight
