import Cut.MixOpenCore
import Cut.MixPlaceApplies

/-!
For each of the three supplies choose any number of windows at
most the common role count. The window and exchange inventories
then realize every combinatorial input to the placement argument.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case Edge Layout Scheme Windows)
open scoped Classical
noncomputable section

theorem realize {T : Tree} {F : Board T} {H m : Finset T.V}
    {f : T.V → T.V} {path : Bool} {K w D n l : ℕ} {kind : Case}
    {u : Fin w → Pos path → T.V} {v : Role × Fin l → T.V} {Y : ℤ}
    (r : Regular F H m f path K) (valid : kind.Valid)
    (t : Template F m path w D n u) (tr : Trades F m kind u l v)
    (lab : Set.InjOn F.p F.P) (range : ∀ x ∈ H, 0 ≤ F.p x ∧ F.p x ≤ Y) :
    ∃ (Q : MixWeight.Core ↥m (Option T.V) T.V (Fin w) path) (A : Finset ↥m),
      Q.Sizes A Y (4*D) (2*K) l ∧ MixPlace.Linked F f Q n := by
  let a : Pattern F H m f path K w D n l := ⟨kind,u,v,r,valid,t,tr⟩
  obtain ⟨A,h⟩ := a.sizes lab range
  exact ⟨_,A,h,a.linked lab⟩

theorem site_range {T : Tree} {H : Finset T.V} {L : ℕ} {p q : T.V → ℤ}
    (h : Sites T L H p) (old : Set.EqOn q p H) :
    ∀ x ∈ H, 0 ≤ q x ∧ q x ≤ (5*H.card : ℤ)*stride L := by
  intro x hx
  rw [old hx]
  exact ⟨(h.range _ hx).1,(h.range _ hx).2.1⟩

theorem path_layouts {T : Tree} {F : Board T} {H m : Finset T.V}
    {p : T.V → ℤ} {f : T.V → T.V} {L K l n : ℕ}
    (r : Regular F H m f true K) (h : Sites T L H p) (old : Set.EqOn F.p p H)
    (lab : Set.InjOn F.p F.P) (site : T.sites ⊆ F.P)
    (long : 10*(5*l+(mᶜ).card+1+T.sites.card) ≤ T.lane.card)
    (many : 4*l+(mᶜ).card ≤ T.leaf.card) :
    MixPlace.Layouts F m f true L H.card 8 K l n := by
  intro w hw
  obtain ⟨u,v,t,b⟩ := path_pools (w := w) (n := n) r.away site (by omega) many
  exact realize r (kind := .path) trivial t b lab (site_range h old)

theorem copy_layouts {T : Tree} {F : Board T} {H m U C : Finset T.V} {g : T.V → ℤ}
    {f : T.V → T.V} {L K k n l : ℕ} {p : Fin k × (Fin k → Fin k)}
    (r : Regular F H m f false K) (h : Sites T L H g) (old : Set.EqOn F.p g H)
    (root : T.R.root ∈ U) (sites : U ⊆ F.P) (good : C ⊆ T.copies U)
    (sh : ∀ x ∈ C, T.shape x p) (lab : Set.InjOn F.p F.P) (owners : Suppliers F C n)
    (many : 9*l+1+(mᶜ).card ≤ C.card) :
    MixPlace.Layouts F m f false L H.card (4*(k+1)) K l n := by
  intro w hw
  obtain ⟨ok,u,v,t,b⟩ := copy_pools (w := w) (l := l) r.away root sites good sh lab owners
    (by omega)
  exact realize r (kind := .copy (rootCount p)) ok t b lab (site_range h old)

theorem forest_layouts {T : Tree} {F : Board T} {H m U A B C : Finset T.V}
    {p : T.V → ℤ} {f : T.V → T.V} {L K l n D d : ℕ}
    (r : Regular F H m f false K) (h : Sites T L H p) (old : Set.EqOn F.p p H)
    (lab : Set.InjOn F.p F.P) (low : 3 ≤ d) (dis : Disjoint A B)
    (sep : T.Separated 20 (A ∪ B)) (sp : T.Separated 20 C)
    (far : ∀ x ∈ A ∪ B, ∀ y ∈ C, ¬ T.Reach 10 x y)
    (good : ∀ x ∈ A ∪ B, x ∈ T.leaf ∧ T.Clear U D 20 x)
    (deg : ∀ x ∈ C, T.G.degree x = d)
    (enough : l + (mᶜ).card ≤ A.card)
    (many : 4*l + (mᶜ).card ≤ B.card) (extra : 4*l + (mᶜ).card ≤ C.card) :
    MixPlace.Layouts F m f false L H.card (4*(D+1)) K l n := by
  intro w hw
  obtain ⟨u,v,t,b⟩ := forest_pools (w := w) (n := n) r.away dis sep sp far good deg
    (by omega) many extra
  exact realize r (kind := .forest d) low t b lab (site_range h old)

#print axioms path_layouts
#print axioms copy_layouts
#print axioms forest_layouts

end
end Cut.MixOpen
