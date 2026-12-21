import Cut.MixGroupPair
import Cut.MixGroupAllocate

/-!
Numerical capacity is stated using only the load formulas,
before evaluating any menu. A single bound on the individual
mark probabilities controls joint authorization at all sites.
-/

namespace Cut.MixSelect.LibraryAccess
open MixMark MixMenu MixRepair Finset
open scoped Classical
noncomputable section

def supply {path : Bool} (D : MixWeight.Reserve path) (zero : Bool) : Asset → ℝ
  | .anchor a _ => D.mark a
  | .label j => 1 - MixWeight.Windows.labelLoss D j
  | .length j => 1 - (MixWeight.Windows.stepLoss D (MixWeight.hit j) +
      (if zero then D.mark j else 0))

variable {r M W : ℕ} {path : Bool} {K : ℤ} (p : Library path M K r)
    (c : Rates (width r)) (z : MixWeight.Tuple path → ℝ)
    (C : Type*) (zero : Bool)

theorem accessible (a : Number path M) :
    supply (p.measure c z) zero a.val ≤ (book p c C zero).chance (.inr a) := by
  rw [chance]
  obtain ⟨j,_,_,e|e|e⟩ := mem_numbers.mp a.property
  · rw [e,supply,p.label_freq]
    exact p.label_cap c _ _
  · rw [e,supply,p.fee_freq,p.anchor_freq]
    exact p.length_cap c _ _
  rw [e,head,supply,p.anchor_freq,p.accepted]
  exact le_rfl

theorem single {ξ : ℝ} (thin : (c.θ+c.ψ)*(width r:ℝ) ≤ ξ)
    (j : ℤ) :
    1-3*ξ ≤ p.fractionFree c zero (.label j) ∧
    1-3*ξ ≤ p.fractionFree c zero (.length j) := by
  have cap (a : Asset) := (p.freq_cap c a).trans thin
  have aux (b : Bool) (a : Asset) : (if b then p.freq c a else 0) ≤ ξ :=
    by split; exact cap a; exact (p.freq_nonneg c a).trans (cap a)
  have pos := (p.freq_nonneg c (.label j)).trans (cap (.label j))
  refine ⟨le_trans ?_ (p.label_cap c j zero),le_trans ?_ (p.length_cap c j zero)⟩
  · linarith [cap (.label j),cap (head path M j),aux path (head path M (j-gap M))]
  linarith [cap (.length j),aux zero (head path M j)]

variable {S R : Type*} [Fintype S] (u : S → ℤ) (w : 0 < W)
    [DecidableEq C] (P : Rows (Object C path M ⊕ Group M W u) R)

structure Caps (a : S → ℝ) (β γ ξ : ℝ) : Prop where
  thin : (c.θ+c.ψ)*(width r:ℝ) ≤ ξ
  pos : ∀ s, 0 ≤ a s
  total : (∑ s, a s)*β ≤ 1
  scale : 0 ≤ β
  slack : γ ≤ (1-6*ξ)*β
  limit : ∀ g, P.demand (.inr g) ≤ γ*a g.s

theorem demand_same {X Y : Type*} (P : Rows X Y) (v : X)
    (d e : DecidableEq X) : @Rows.demand X Y d P v = @Rows.demand X Y e P v := by
  rw [Subsingleton.elim d e]

theorem allocations {a : S → ℝ} {β γ ξ : ℝ} (h : Caps c C u P a β γ ξ) :
    ∃ cost : Offer S, (Group.grid path C M u w).Fits P (book p c C zero) cost := by
  have small : γ ≤ (1-2*(3*ξ))*β := by rw [show (2:ℝ)*(3*ξ) = 6*ξ by ring]; exact h.slack
  refine (Group.grid path C M u w).scaled P (book p c C zero) h.pos h.total h.scale
    (τ := 3*ξ) small ?_ ?_ ?_
  · intro g
    change 1-3*ξ ≤ (book p c C zero).chance (.inr (number path M (.label g.y)))
    rw [chance,g.label_val]
    exact (single p c zero h.thin _).1
  · intro g
    change 1-3*ξ ≤ (book p c C zero).chance (.inr (number path M (.length g.d)))
    rw [chance,g.fee_val]
    exact (single p c zero h.thin _).2
  intro g
  exact (demand_same P _ _ _).trans_le (h.limit g)

#print axioms accessible
#print axioms allocations

end
end Cut.MixSelect.LibraryAccess
