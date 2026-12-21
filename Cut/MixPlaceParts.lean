import Cut.MixPlaceDistinct

/-!
Each component meets at most twice its order in regular edges.
-/

namespace Cut.MixPlace.Linked
open G57 MixSupply Slice MixWeight MixClose MixOpen Finset
open scoped Classical
noncomputable section

variable {T : Tree} {F : Board T} {H m : Finset T.V} {f : T.V → T.V}
    {path : Bool} {w n K : ℕ} {Q : Core ↥m (Option T.V) T.V (Fin w) path}

variable (h : Linked F f Q n)
include h

theorem parts (r : Regular F H m f path K) (i : T.V) :
    (univ.filter (fun x => Q.L.comp x = i)).card ≤ 2*K ∧
    (Q.s.filter (fun g => Q.L.comp g.left = i)).card ≤ 2*K := by
  refine ⟨(h.block r i).trans (by omega),?_⟩
  have size : ((univ : Finset Bool) ×ˢ piece mᶜ univ f i).card ≤ 2*K := by
    rw [card_product,card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_left 2 (r.split.size i)
  refine le_trans (card_le_card_of_injOn (index T (m := m)) ?_ ?_) size
  · intro g hg
    obtain ⟨arc,owner⟩ := mem_filter.mp hg
    have a := (h.component g.left).symm.trans owner
    apply mem_product.mpr
    refine ⟨mem_univ _,mem_piece.mpr ⟨mem_univ _,?_⟩⟩
    have good (x : ↥m) (hx : f x.val = i) : x.val ∉ mᶜ ∧ f x.val = i :=
      ⟨fun no => mem_compl.mp no x.property,hx⟩
    cases g with
    | contact x j => exact good x a
    | mobile x y =>
      change child T.R x.val y.val ∉ mᶜ ∧ f (child T.R x.val y.val) = i
      rcases h.child_end arc with ⟨e,_⟩|⟨e,_⟩
      · rw [e]
        exact good x a
      rw [e]
      exact good y ((r.same x.property y.property ((h.mobile _ _).mp (.inl arc))).symm.trans a)
  exact fun _ a _ b e => h.distinct (mem_filter.mp a).1 (mem_filter.mp b).1 e

#print axioms parts

end
end Cut.MixPlace.Linked
