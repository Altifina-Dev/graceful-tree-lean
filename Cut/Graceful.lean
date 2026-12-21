import Cut.MixCopies
import Cut.MixForestFinish
import Cut.MixInputRosterPathFinish
import Cut.CutForm
import Cut.PileFinal

/-!
The large-order cut theorem. The mixed construction applies to
every fixed density. With few nonleaves we use the pile argument,
and with few leaves we use the long chains of the skeleton.
-/

namespace Cut
open G57

universe u

theorem positive_fractions : PositiveFractions.{u} :=
  MixSupply.of_supplies (fun _ _ => MixCopies.solved)
    MixForest.byForest MixInput.byPaths

theorem mixed (η : ℝ) (p : 0 < η) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → n₀ ≤ Fintype.card V →
      η*Fintype.card V ≤ (leaves G:ℝ) →
      η*Fintype.card V ≤ ((Fintype.card V - leaves G : ℕ):ℝ) → Graceful G :=
  positive_fractions.real η p

theorem quantitative : Quantitative.{u} :=
  reduction_after_few positive_fractions

theorem cut_bounds : CutBounds.{u} :=
  quantitative.bounds

theorem rainbow : LargeOrders :=
  rainbow_large quantitative

theorem rainbow_spanning :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.IsTree → N₀ ≤ Fintype.card V-1 → Rainbow G :=
  quantitative.rainbow

#print axioms positive_fractions
#print axioms mixed
#print axioms quantitative
#print axioms cut_bounds
#print axioms rainbow
#print axioms rainbow_spanning

end Cut
