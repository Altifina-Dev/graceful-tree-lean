import Cut.MixWeightEdgeCount
import Cut.MixWeightLarge

/-! A direct interface from the fixed opening and the integer
regular-forest counts to the accurate plan. Only the marked
tuple measure and its deterministic identities are reserve data. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


open MixSupply

variable {T : Tree} {P m : Finset T.V} {M S a e G b u q : ℕ} {p : T.V → ℤ}
    {J C W : Type*} [Fintype W] {path : Bool} (Q : Core ↥m J C W path)
variable {D : Reserve path} {A : Finset ↥m} {Y : ℤ} {d k l : ℕ} {ε α τ ω γ : ℝ}

theorem prepare (size : T.size = M+S+1) (loss : MixOpen.Loss T P m a e)
    (edges : Q.s.card = (regularEdges T P m).card)
    (gap : (S : ℝ) ≤ ε*(M+1)) (spent : (P.card : ℝ)+e+1 ≤ ε*(M+1))
    (slack : 0 < α) (thin : α ≤ 1) (w : 0 < τ) (tiny : 384*d*τ ≤ α^2)
    (supply : 2*α*(M+1) ≤ (l : ℝ))
    (windows : τ/2*(M+1) ≤ (Fintype.card W : ℝ) ∧ (Fintype.card W : ℝ) ≤ τ*(M+1))
    (sizes : Q.Sizes A Y d k l)
    (sparse : MixOpen.Sparse T P p M G b)
    (center : path = true → ∀ x ∈ P, 100*p x < 45*(M : ℤ) ∨ 55*(M : ℤ) < 100*p x)
    (ep : 0 < ε) (et : 30000*ε ≤ 1) (space : 1 ≤ ε*G)
    (wp : 0 < ω) (low : ω ≤ ε) (high : 2*ω*q ≤ ε)
    (cut : T.size ≤ q*u) (room : u ≤ M) (site : (Y : ℝ) ≤ ω^2*(M+1))
    (burden : (b : ℝ)+16 ≤ ε*u)
    (valid : D.Valid (M+1) (γ/(M : ℝ)^(arity path-1)))
    (gp : 0 ≤ γ) (small : 60000*γ ≤ τ) (marks : ∀ a, D.mark a ≤ 1)
    (big : Large M k u ε τ ω) :
    Q.Setup A (M+1) Y d k l u G b α τ ε ω γ
      (MixOpen.fixed T P p M) (MixOpen.charges T P p M) D := by
  have t : M+1 ≤ q*u := by omega
  have offset := big.offset et wp low high t room site
  refine ⟨sizes,core_ratios Q size loss edges gap spent slack thin w tiny supply windows,
    offset,opening sparse ep et room burden space offset.bound,
    opening_avoid center,?_,gp,small,marks⟩
  simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one,add_sub_cancel_right] using valid

#print axioms prepare

end Cut.MixWeight
