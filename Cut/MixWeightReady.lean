import Cut.MixWeightSites
import Cut.MixInputRosterLimits

/-! Enter the placement step from the common tree parameters.
The setup records all equalities definitionally, including the
site tests, the fixed sets and the supplied numerical layout. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


open MixSupply

variable {T : Tree} {P m H : Finset T.V} {M S a e G b u q : ℕ} {p : T.V → ℤ}
    {J C W : Type*} [Fintype W] {path : Bool} (Q : Core ↥m J C W path)
variable {D : Reserve path} {A : Finset ↥m} {Y : ℤ} {d k l : ℕ} {ε α τ γ : ℝ}
    {B L d₀ Δ n g : ℕ} {ψ δ : ℝ}

theorem ready (size : T.size = M+S+1) (loss : MixOpen.Loss T P m a e)
    (edges : Q.s.card = (regularEdges T P m).card)
    (limits : MixInput.RosterLimits T.size M S G B b u d₀ Δ n g a e q ψ δ ε)
    (old : P.card ≤ n)
    (slack : 0 < α) (thin : α ≤ 1) (w : 0 < τ) (tiny : 384*d*τ ≤ α^2)
    (supply : 2*α*(M+1) ≤ (l : ℝ))
    (windows : Fintype.card W = windowCount (M+1) τ)
    (sizes : Q.Sizes A Y d k l)
    (sparse : MixOpen.Sparse T P p M G b)
    (center : path = true → MixOpen.Central T P p M)
    (ep : 0 < ε) (et : 30000*ε ≤ 1)
    (site : (Y : ℝ) ≤ (frequency ε q)^2*(M+1))
    (valid : D.Valid (M+1) (γ/(M : ℝ)^(arity path-1)))
    (gp : 0 ≤ γ) (small : 60000*γ ≤ τ) (marks : ∀ a, D.mark a ≤ 1)
    (big : Large M k u ε τ (frequency ε q)) :
    Q.Setup A (M+1) Y d k l u G b α τ ε (frequency ε q) γ
      (MixOpen.fixed T P p M) (MixOpen.charges T P p M) D := by
  obtain ⟨wp,low,high⟩ := frequency_bounds ep q
  have room : u ≤ M := by
    have := limits.limits.cut
    have := limits.limits.narrow
    omega
  refine prepare Q size loss edges limits.gap ?_ slack thin w tiny supply ?_
    sizes sparse ?_ ep et limits.space wp low high limits.cut room site limits.burden
    valid gp small marks big
  · linarith only [limits.spent,Nat.cast_le (α := ℝ) |>.mpr old]
  · have z := big.windows
    rw [windows]
    push_cast at z
    exact z
  intro t x hx
  by_contra! h
  exact center t (p x) h.1 h.2 (mem_image_of_mem _ hx)

#print axioms ready

end Cut.MixWeight
