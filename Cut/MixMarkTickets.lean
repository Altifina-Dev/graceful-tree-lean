import Cut.Dict
import Cut.MixMenuDegree
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
Expose the ordinary rows of the finite dictionary as a single
finite type, retaining the bound on visits to a given resource.
-/

namespace Cut.MixMark

open Finset MixMenu
open scoped Classical
noncomputable section

variable {A S R : Type*} [DecidableEq R] {P : Dict.Data A S R}
    {D : A → Finset S} {k b d : ℕ}

abbrev Ticket (P : Dict.Data A S R) (D : A → Finset S) :=
  Σ i : ↥P.tags, ↥(D i.val)

def roster (P : Dict.Data A S R) (D : A → Finset S) (x : Ticket P D) :=
  P.row x.1.val x.2.val

theorem number (h : Dict.Library P k b d D) :
    Fintype.card (Ticket P D) = P.tags.card*k := by
  change Fintype.card (Σ i : ↥P.tags, ↥(D i.val)) = _
  rw [Fintype.card_sigma]
  simp [fun i : ↥P.tags => h.size _ i.property]

private theorem tally {Z : Type*} (t : Finset Z) (q : Z → Prop) [DecidablePred q] :
      (t.filter q).card = ∑ z ∈ t, if q z then 1 else 0 := by
    rw [← sum_filter]
    simp

theorem visits (r : R) :
    (back (roster P D) r).card = Dict.degree P.tags D P.row r := by
  unfold back Dict.degree Dict.load
  rw [tally,Fintype.sum_sigma]
  conv_rhs => rw [← sum_coe_sort]
  apply sum_congr rfl
  intro a _
  conv_rhs => rw [tally,← sum_coe_sort]
  apply sum_congr rfl
  intro t _
  by_cases h : r ∈ P.row a.val t.val <;> simp [roster,h]

theorem bounded (h : Dict.Library P k b d D) {u : ℕ}
    (m : ∀ r, Dict.degree P.tags D P.row r ≤ u) :
    Bounded (b+u) (roster P D) := by
  refine ⟨fun i => (h.width _ i.1.property _ i.2.property).trans (Nat.le_add_right _ _),?_⟩
  intro r
  exact ⟨back (roster P D) r,(visits r).trans_le ((m r).trans (Nat.le_add_left _ _)),
    fun _ e => mem_back.mpr e⟩

#print axioms bounded
#print axioms number

end
end Cut.MixMark
