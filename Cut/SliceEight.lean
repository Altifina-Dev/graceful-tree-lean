import Cut.SliceBatch

/-!
Choose all eight positions of a group together. With at most one
earlier neighbor per vertex, the eight affine comparisons of lengths
are enough, even when some vertices have no earlier neighbor.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh Piles
open scoped Classical

variable {V : Type*} {R : Rooting V} {w x : V} {A H : Finset V} {χ : V → Bool}
    {S : ℤ} {f : V → Slot} {k : ℕ}

theorem Placed.eight (p : Placed S R w x A χ false H f)
    (a : Large S) (path : Path R w x χ) (old : Closed R H)
    (hg : 0 < groups S) (few : (H.card : ℤ) ≤ 20 * groups S)
    (e : Heavy.Index ↪ V)
    (take : ∀ i, e i ∈ side A χ (χ R.root) ∧ e i ∉ H) :
    ∃ (d : ℤ) (g : V → Slot), Parameter S d ∧
      (∀ i, g (e i) = Heavy.slot S d i) ∧ Allowed R H (univ.image e) f g := by
  choose z hz _ fixedNeighbor using
    fun i => p.neighbor path old (e i) (take i).1 (take i).2
  have lab : ((H.image f).card : ℤ) ≤ 20 * groups S :=
    le_trans (Int.ofNat_le.mpr card_image_le) few
  have pay : (((arcs R H).image (edgeCost R f)).card : ℤ) ≤ 20 * groups S :=
    le_trans (Int.ofNat_le.mpr (card_image_le.trans (card_le_card (arcs_sub _ _)))) few
  obtain ⟨d,h,inj,free,safe,clear⟩ := Heavy.place a hg _ _ lab pay z hz
  let g (v : V) := Heavy.slot S d (Function.invFun e v)
  have eg (i) : g (e i) = Heavy.slot S d i := by
    unfold g
    rw [Function.leftInverse_invFun e.injective i]
  refine ⟨d,g,h,eg,?_,?_,?_,?_⟩
  · intro u hu v hv eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    rw [eg,eg] at eq
    exact congrArg e (inj eq)
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    rw [eg]
    exact free _
  · intro u hu v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    rw [eg,fixedNeighbor i v hv]
    exact clear i
  intro u hu v hv r hr s hs eq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hr
  rw [eg,eg,fixedNeighbor i v hv,fixedNeighbor j s hs] at eq
  have eij : i = j := safe eq
  subst j
  exact ⟨rfl,one_neighbor old (take i).2 hv hs⟩

end Cut.Slice
