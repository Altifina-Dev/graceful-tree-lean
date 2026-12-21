import Cut.MixOpenTemplate
import Cut.MixWeightCore

/-!
The regular layout inherits the original component names. Each
mobile edge occurs once, and every contact records the local
label of the previously placed endpoint.
-/

namespace Cut.MixPlace
open G57 MixSupply Slice MixWeight MixClose MixOpen Finset
open scoped Classical
noncomputable section

variable {T : Tree} {F : Board T} {H m : Finset T.V} {f : T.V → T.V}
    {path : Bool} {w n K : ℕ} {Q : Core ↥m (Option T.V) T.V (Fin w) path}

structure Linked (F : Board T) (f : T.V → T.V)
    (Q : Core ↥m (Option T.V) T.V (Fin w) path) (n : ℕ) : Prop where
  component : ∀ x, Q.L.comp x = f x.val
  mobile : ∀ x y, nextTo Q.s x y ↔ T.G.Adj x.val y.val
  touch : ∀ x a, Edge.contact x a ∈ Q.s ↔ meets F x.val a
  inside : ∀ i j, ¬ retained j → ∀ y, T.G.Adj (Q.U.slot i j).val y → y ∈ m
  limited : MixOpen.Limited F (fun i => (Q.U.slot i (MixWeight.Reserve.first path)).val) n

namespace Linked
variable (h : Linked F f Q n)
include h

theorem block (r : Regular F H m f path K) (i : T.V) :
    (univ.filter (fun x => Q.L.comp x = i)).card ≤ K := by
  refine le_trans (card_le_card_of_injOn Subtype.val ?_
    (fun _ _ _ _ e => Subtype.ext e)) (r.split.size i)
  intro x hx
  exact mem_piece.mpr ⟨mem_univ _,fun no => (mem_compl.mp no) x.property,
    (h.component x).symm.trans (mem_filter.mp hx).2⟩

#print axioms block

end Linked
end
end Cut.MixPlace
