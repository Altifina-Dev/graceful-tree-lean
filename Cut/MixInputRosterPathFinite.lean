import Cut.MixInputRosterPath
import Cut.MixInputRosterScale
import Cut.MixPlaceApplies

/-!
For path windows the regular contacts are all with leaf parents.
The numerical step may request any number of windows up to
the exchange count after the opening has already been fixed.
-/

namespace Cut.MixInput
open G57 MixSupply MixClose MixOpen Finset
open MixPlace (Applies Layouts Bounds)
open scoped Classical
noncomputable section

universe v

def PathLayouts :=
  ∀ {T : Tree.{v}} {F : Board T} {H m : Finset T.V} {p : T.V → ℤ} {f : T.V → T.V}
    {L K l n : ℕ},
    Regular F H m f true K → Sites T L H p → Set.EqOn F.p p H → Set.InjOn F.p F.P →
    T.sites ⊆ F.P → 10*(5*l+(mᶜ).card+1+T.sites.card) ≤ T.lane.card →
    4*l+(mᶜ).card ≤ T.leaf.card → Layouts F m f true L H.card 8 K l n

variable {T : Tree.{v}} {H : Finset T.V} {p : T.V → ℤ} {B L k K a t m c z : ℕ}

theorem path_instance (realize : PathLayouts.{v})
    (finish : Applies.{v} (2*B) 8 3 c 0 z L (rosterFactor L (6*a)) t K m)
    (bp : 0 < B) (large : B*100 ≤ a) (cut : B ≤ K+1)
    (scale : RosterScale T.size H.card L L 3 0 c z 100 a t m)
    (small : 16*c*(1+T.contacts.card+T.size/(K+1)) ≤ T.size)
    (sup : T.size ≤ 2*B*(T.size/B))
    (many : 100*(T.size/B) ≤ min T.leaf.card T.lane.card)
    (slow : 60*supplierGap L c*L^3 ≤ k)
    (sites : PathSites T L k H p) (stock : T.leaf.card ≤ 3*T.stock k) :
    Graceful T.G := by
  let S := rowSize T.size a L
  let M := interior T.size S
  let l := T.size/B
  have within : S ≤ 3*rowSize T.size a L := by unfold S; omega
  have ready : PathReady T H p S L k K l :=
    ⟨sites,scale.band.positive,scale.short,scale.portion bp large within,
      many.trans (min_le_left _ _),many.trans (min_le_right _ _),stock,
      Nat.div_le_div_left cut bp⟩
  obtain ⟨F,A,y,u,f,V,j,old,sound,sparse,menu,center,r,later,out,placed,few,loss⟩ :=
    ready.opening (scale.supplier slow)
  obtain ⟨size,big⟩ := scale.length le_rfl within
  obtain ⟨long,enough⟩ := ready.pools placed few loss
  have limits : Bounds T.size M S L L (error (supplierGap L c) S H) (rosterIndex L S)
      3 0 F.P.card (∅ : Finset T.V).card (pathLost T j K) (pathLost T j K*2)
      (rosterFactor L (6*a)) c z := by
    intro ψ δ ε pos le pay rate cash
    have v := scale.input pos le pay rate cash le_rfl within
    exact v.paths (Nat.le_add_left _ _) small placed few
  apply finish big sup scale.sites size sound (fun _ => center) sparse menu r later loss limits
  · exact realize r sites.toSites old sound.1.labels (sites.lower.trans r.sites) long enough
  intro w P model
  exact path_roster sites r model old out _

#print axioms path_instance

end
end Cut.MixInput
