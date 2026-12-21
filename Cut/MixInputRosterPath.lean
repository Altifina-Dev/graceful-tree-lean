import Cut.MixInputRosterPortion
import Cut.MixOpenPathPools

/-!
The length-three windows and the degree-two exchange vertices
are chosen after the separator. Even counting every placed vertex
as unavailable leaves enough disjoint path fragments.
-/

namespace Cut.MixInput
open MixSupply MixClose MixOpen Finset
open scoped Classical
noncomputable section

def pathLost (T : Tree) (j K : ℕ) := j + T.contacts.card + T.size/(K+1) + 1

structure PathReady (T : Tree) (H : Finset T.V) (p : T.V → ℤ) (S L k K l : ℕ) : Prop where
  sites : PathSites T L k H p
  positive : 0 < S
  short : H.card ≤ S
  window : 100*S ≤ l
  count : 100*l ≤ T.leaf.card
  lanes : 100*l ≤ T.lane.card
  supply : T.leaf.card ≤ 3*T.stock k
  split : T.size/(K+1) ≤ l

variable {T : Tree} {H P m : Finset T.V} {p : T.V → ℤ} {F : Board T}
    {M S L K D k l j : ℕ}

namespace PathReady
variable (h : PathReady T H p S L k K l)
include h

theorem long : 18*(extent L S+1+T.sites.card) ≤ T.lane.card := by
  have cmp : extent L S ≤ S := Nat.div_le_self _ _
  have := (card_le_card h.sites.lower).trans h.short
  have := h.positive
  have := h.window
  have := h.lanes
  omega

theorem pools (placed : P.card ≤ H.card+j+S) (guard : j ≤ 18*(extent L S+1))
    (loss : Loss T P m (pathLost T j K) (pathLost T j K*2)) :
    10*(5*l+(mᶜ).card+1+T.sites.card) ≤ T.lane.card ∧
      4*l+(mᶜ).card ≤ T.leaf.card := by
  have cmp : extent L S ≤ S := Nat.div_le_self _ _
  have gone := lost_mobile loss
  unfold pathLost at gone
  have := card_le_card h.sites.lower
  have := h.short
  have := h.positive
  have := h.window
  have := h.lanes
  have := h.count
  have := h.split
  have := T.contacts_bound
  omega

theorem opening (room : Room H L S M D k) :
    ∃ F : Board T, ∃ A y m f V j, Set.EqOn F.p p H ∧ F.Sound 2 S M ∧
      MixOpen.Sparse T F.P F.p M L (error D S H) ∧ Menu T F.P F.p M S L A y ∧
      Central T F.P F.p M ∧ Regular F H m f true K ∧ Later F true 2 S 0 3 A m ∅ V ∧
      Disjoint m T.contacts ∧ F.P.card ≤ H.card+j+S ∧ j ≤ 18*(extent L S+1) ∧
      Loss T F.P m (pathLost T j K) (pathLost T j K*2) := by
  have support := h.supply
  have := h.count
  have := h.positive
  have := h.window
  obtain ⟨P,q,A,y,J,o,central,g,few,sub,_,placed,half⟩ :=
    path_open room h.sites (by omega) h.long
  obtain ⟨m,f,V,r,t,out,loss⟩ :=
    path_regular h.sites o.frame.old g o.menu sub half (by omega) K 2 (by decide : 1 ≤ 3)
  exact ⟨⟨P,q⟩,A,y,m,f,V,J.card,o.old,site_sound h.sites.toSites o.old o.frame,
    o.strip,o.menu,central,r,t,out.mono_right subset_union_right,placed,few,loss⟩

#print axioms opening
#print axioms pools

end PathReady
end
end Cut.MixInput
