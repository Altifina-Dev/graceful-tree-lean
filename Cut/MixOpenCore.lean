import Cut.MixOpenBias
import Cut.MixPlaceParts
import Cut.MixWeightSizes

/-!
Assemble the combinatorial core. Nothing in its construction
depends on the reserve, radius, or choice of a component subset.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case Edge Layout Scheme Windows)
open scoped Classical
noncomputable section

namespace Pattern
variable {T : Tree} {F : Board T} {H m : Finset T.V} {f : T.V → T.V}
    {path : Bool} {K w D n l : ℕ} (a : Pattern F H m f path K w D n l)

def core (lab : Set.InjOn F.p F.P) : MixWeight.Core ↥m (Option T.V) T.V (Fin w) path where
  p := a.p
  L := a.L
  U := a.win
  s := a.s
  rank := rank (T := T) (m := m)
  others := a.L.others
  ok := a.valid
  valid := a.admissible
  edges := a.L.tags_perm a.p a.s (a.counts lab) a.admissible
  vertices := a.L.vertices_perm a.p a.s (a.counts lab)
  shape := a.shape
  order := a.traversal lab

theorem linked (lab : Set.InjOn F.p F.P) : MixPlace.Linked F f (a.core lab) n :=
  ⟨fun _ => rfl,a.adjacent,a.touch,a.internal,a.temp.limited⟩

theorem sizes {Y : ℤ} (lab : Set.InjOn F.p F.P) (range : ∀ x ∈ H, 0 ≤ F.p x ∧ F.p x ≤ Y) :
    ∃ B, (a.core lab).Sizes B Y (4*D) (2*K) l := by
  obtain ⟨B,h,free⟩ := a.free
  refine ⟨B,fun q => (a.counts_eq q).ge,h,free,a.bias lab,?_,(a.linked lab).parts a.regular⟩
  intro x b h
  obtain ⟨y,m,e,rfl⟩ := (a.touch _ _).mp h
  exact range _ (a.regular.touch x.val x.property y m e)

end Pattern

#print axioms Pattern.linked
#print axioms Pattern.sizes

end
end Cut.MixOpen
