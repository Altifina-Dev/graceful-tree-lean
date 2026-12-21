import Cut.MixWeightWitness

/-! Bijection of regular edges with the child indices they pay.
An exchange may point towards either the parent or the child. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


namespace Census
open G57 MixSupply Slice MixOpen MixClose MixPlace

variable {T : Tree} {F : Board T} {H m : Finset T.V} {f : T.V → T.V}
    {path : Bool} {w n K X S M : ℕ} {Q : Core ↥m (Option T.V) T.V (Fin w) path}
    {g h : Edge ↥m} {x y u v : T.V}

theorem source (r : Regular F H m f path K)
    (a : ends F g x y) (b : T.G.Adj x y) :
    ∃ z ∈ regularEdges T F.P m, witnesses F z g := by
  have info : x ∈ m ∧ y ∈ F.P ∪ m := by
    cases g with
    | mobile i j => exact ⟨a.1 ▸ i.property,mem_union_right _ (a.2 ▸ j.property)⟩
    | contact i _ => exact ⟨a.1 ▸ i.property,mem_union_left _ a.2.1⟩
  have no := disjoint_left.mp r.away info.1
  have yes : x ∈ F.P ∪ m := mem_union_right _ info.1
  obtain ⟨ne,e|e⟩ := T.neighbors.mp b
  · have t := T.R.ne_root ne e
    refine ⟨x,mem_sdiff.mpr ⟨mem_arcs.mpr ⟨yes,t,e.symm ▸ info.2⟩,
      fun h => no (mem_arcs.mp h).1⟩,Or.inl ?_⟩
    rwa [e]
  have t := T.R.ne_root ne.symm e
  refine ⟨y,mem_sdiff.mpr ⟨mem_arcs.mpr ⟨info.2,t,e.symm ▸ yes⟩,
    fun h => no (e ▸ (mem_arcs.mp h).2.2)⟩,Or.inr ?_⟩
  rwa [e]

variable (link : Linked F f Q n)
include link

theorem every_edge (r : Regular F H m f path K) (mg : g ∈ Q.s) :
    ∃ x ∈ regularEdges T F.P m, witnesses F x g := by
  cases g with
  | mobile i j => exact source r ⟨rfl,rfl⟩ ((link.mobile i j).mp (.inl mg))
  | contact i a =>
    obtain ⟨y,m,b,e⟩ := (link.touch i a).mp mg
    exact source r ⟨rfl,m,e⟩ b

theorem every_child (hx : x ∈ regularEdges T F.P m) :
    ∃ g ∈ Q.s, witnesses F x g := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  obtain ⟨c,ne,d⟩ := mem_arcs.mp a
  have t : T.G.Adj x (T.R.parent x) := by
    rw [← T.based.graph]
    exact T.R.adj_parent ne
  rcases mem_union.mp c with i|i <;> rcases mem_union.mp d with j|j
  · exact (b (mem_arcs.mpr ⟨i,ne,j⟩)).elim
  · let y : ↥m := ⟨_,j⟩
    exact ⟨.contact y (F.p x),(link.touch y _).mpr ⟨x,i,t.symm,rfl⟩,Or.inr ⟨rfl,i,rfl⟩⟩
  · let y : ↥m := ⟨_,i⟩
    exact ⟨.contact y (F.p (T.R.parent x)),(link.touch y _).mpr ⟨_,j,t,rfl⟩,Or.inl ⟨rfl,j,rfl⟩⟩
  let y : ↥m := ⟨_,i⟩
  let z : ↥m := ⟨_,j⟩
  rcases (link.mobile y z).mpr t with h|h
  · exact ⟨.mobile y z,h,Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨.mobile z y,h,Or.inr ⟨rfl,rfl⟩⟩

theorem count (r : Regular F H m f path K) (s : F.Sound X S M) :
    Q.s.card = (regularEdges T F.P m).card := by
  choose v hit witness using fun g (m : g ∈ Q.s) => every_edge link r m
  apply card_bij v hit
  · intro g mg h mh eq
    exact same_edge r mg mh (eq ▸ witness g mg) (witness h mh)
  intro x hx
  obtain ⟨g,mg,w⟩ := every_child link hx
  exact ⟨g,mg,same_child s (hit g mg) hx (witness g mg) w⟩

#print axioms count
end Census

end Cut.MixWeight
