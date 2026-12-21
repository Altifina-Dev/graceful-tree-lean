import Cut.MixWeightCore
import Cut.MixWeightCoverage
import Cut.MixOpenFrame

/-! The opening supplies exactly the spacing needed in the
finite estimates. Its local interval ends at M and hence has
M+1 integer ranks. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


variable {T : MixSupply.Tree} {A : Finset T.V} {p : T.V → ℤ}
    {M G b u : ℕ} {R : ℤ} {ε : ℝ}

theorem opening (s : MixOpen.Sparse T A p M G b)
    (pos : 0 < ε) (tiny : 30000*ε ≤ 1) (room : u ≤ M)
    (burden : (b : ℝ)+16 ≤ ε*u) (space : 1 ≤ ε*G) (radius : (R : ℝ) ≤ ε*u) :
    Spacing (MixOpen.fixed T A p M) (MixOpen.charges T A p M) (M+1) R u G b ε := by
  refine ⟨pos,tiny,by omega,burden,space,radius,?_,s.bills,s.low,?_⟩
  · intro x hx
    have := (mem_filter.mp hx).2
    omega
  intro j
  rw [add_sub_cancel_right]
  exact s.high j

theorem opening_avoid {path : Bool} (center : path = true →
    ∀ x ∈ A, 100*p x < 45*(M : ℤ) ∨ 55*(M : ℤ) < 100*p x) :
    path = true → ∀ a : ℤ, 45*((M:ℤ)+1-1) ≤ 100*a → 100*a ≤ 55*((M:ℤ)+1-1) →
      a ∉ MixOpen.fixed T A p M := by
  intro h a lo hi m
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp m).1
  have := center h _ hx
  omega

#print axioms opening
#print axioms opening_avoid

end Cut.MixWeight
