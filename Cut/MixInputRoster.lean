import Cut.MixPlaceRoster
import Cut.MixCloseModel
import Cut.MixOpenPathRegular

/-!
Contacts of a mobile component determine a unique site by its
label. In the path opening the regular forest has no nonleaf
contact, so its weights can be the original leaf counts.
-/

namespace Cut.MixInput
open G57 MixSupply MixClose MixOpen MixPlace Finset
open scoped Classical
noncomputable section

variable {T : Tree} {J C W : Type*} [Fintype W] {path : Bool} {F : Board T}
    {m H U A B : Finset T.V} {p : T.V → ℤ} {f : T.V → T.V}
    {P : MixWeight.Plan ↥m J C W path} {M L K d k n : ℕ}

private theorem site (r : Regular F H m f path K) (m₀ : Model F m P M)
    {a : ℤ} {x : ↥m} (hx : x ∈ atLabel P a) :
    ∃ y ∈ H, T.G.Adj x.val y ∧ F.p y = a := by
  obtain ⟨y,hy,e,z⟩ := (m₀.touch x a).mp (mem_filter.mp hx).2
  exact ⟨y,r.touch _ x.property y hy e,e,z⟩

private theorem adjacent (r : Regular F H m f path K) (m₀ : Model F m P M)
    (s : Sites T L H p) (e : Set.EqOn F.p p H)
    {y : T.V} (hy : y ∈ H) {x : ↥m} (hx : x ∈ atLabel P (F.p y)) :
    T.G.Adj x.val y := by
  obtain ⟨z,hz,a,q⟩ := site r m₀ hx
  have eq : z = y := s.labels hz hy ((e hz).symm.trans (q.trans (e hy)))
  exact eq ▸ a

private theorem count (r : Regular F H m f path K) (m₀ : Model F m P M)
    (s : Sites T L H p) (e : Set.EqOn F.p p H)
    {y : T.V} (hy : y ∈ H) : (atLabel P (F.p y)).card ≤ T.G.degree y := by
  rw [← T.G.card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
  intro x hx
  exact (T.G.mem_neighborFinset _ _).mpr (adjacent r m₀ s e hy hx).symm

theorem leaf_roster {P : MixWeight.Plan ↥m J C W false}
    (h : LeafSites T U A B L K d H p) (r : Regular F H m f false K)
    (m₀ : Model F m P M) (e : Set.EqOn F.p p H)
    (small : ∀ y, y ∉ U → T.G.degree y ≤ n) :
    ∃ v : Roster P T.V T.size L, v.tiny n := by
  let v : Roster P T.V T.size L :=
    ⟨U,fun y => T.G.degree y,F.p,T.size_pos,
      (T.mass_mono (subset_univ _)).trans T.edges,
      h.high.keep (fun _ hy => e (h.hubs hy)),
      fun _ hy _ hz eq => h.labels (h.hubs hy) (h.hubs hz)
        ((e (h.hubs hy)).symm.trans (eq.trans (e (h.hubs hz)))),
      fun y hy => by rw [e (h.hubs hy)]; exact (h.range _ (h.hubs hy)).1,
      fun _ hy => count r m₀ h.toSites e (h.hubs hy)⟩
  refine ⟨v,?_⟩
  intro a off
  by_cases u : (atLabel P a).Nonempty
  · obtain ⟨x,hx⟩ := u
    obtain ⟨y,hy,_,rfl⟩ := site r m₀ hx
    exact (count r m₀ h.toSites e hy).trans (small _ fun hu => off y hu rfl)
  rw [not_nonempty_iff_eq_empty.mp u,card_empty]
  exact Nat.zero_le _

private theorem contact_leaf (h : PathSites T L k H p) (r : Regular F H m f true K)
    (out : Disjoint m T.contacts) {x : ↥m} {y : T.V}
    (hy : y ∈ H) (a : T.G.Adj x.val y) : x.val ∈ pile T.G y := by
  refine Piles.mem_pile.mpr ⟨a.symm,?_⟩
  by_contra no
  rcases mem_union.mp (h.upper hy) with u|u
  · exact disjoint_left.mp out x.property (T.contact_mem (T.mem_core.mpr no) u a)
  exact disjoint_left.mp r.away x.property (r.sites (h.lower ((mem_filter.mp u).2 _ a.symm)))

theorem path_roster {P : MixWeight.Plan ↥m J C W true}
    (h : PathSites T L k H p) (r : Regular F H m f true K)
    (m₀ : Model F m P M) (e : Set.EqOn F.p p H)
    (out : Disjoint m T.contacts) (n : ℕ) :
    ∃ v : Roster P T.V T.size L, v.tiny n := by
  have sub := T.parents_sites.trans h.lower
  have sum : ∑ y ∈ T.parents, pileSize T y ≤ 2*T.size := by
    unfold pileSize
    rw [T.leaf_total]
    have : T.leaf.card ≤ T.size := card_le_univ _
    omega
  have few (y : T.V) (hy : y ∈ T.parents) :
      (atLabel P (F.p y)).card ≤ pileSize T y := by
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro x hx
    exact contact_leaf h r out (sub hy) (adjacent r m₀ h.toSites e (sub hy) hx)
  let v : Roster P T.V T.size L :=
    ⟨T.parents,pileSize T,F.p,T.size_pos,sum,h.high.keep (fun _ hy => e (sub hy)),
      fun _ hy _ hz eq => h.labels (sub hy) (sub hz)
        ((e (sub hy)).symm.trans (eq.trans (e (sub hz)))),
      fun y hy => by rw [e (sub hy)]; exact (h.range _ (sub hy)).1,few⟩
  refine ⟨v,?_⟩
  intro a off
  have empty : ¬ (atLabel P a).Nonempty := by
    rintro ⟨x,hx⟩
    obtain ⟨y,hy,adj,eq⟩ := site r m₀ hx
    obtain ⟨leaf,par⟩ := T.leaf_pile.mp (contact_leaf h r out hy adj)
    exact off y (mem_image.mpr ⟨x.val,leaf,par⟩) eq.symm
  rw [not_nonempty_iff_eq_empty.mp empty,card_empty]
  exact Nat.zero_le _

#print axioms leaf_roster
#print axioms path_roster

end
end Cut.MixInput

namespace Cut.MixSupply
open Filter Finset
open scoped Classical

theorem Hubs.degree {T : Family} {H : Sets T} (h : Hubs T H)
    (g : Grows (orders T)) (a : ℕ) :
    ∀ᶠ i in U, ∀ n : ℕ, (T i).size ≤ a*(n+1) →
      ∀ y, y ∉ H i → (T i).G.degree y ≤ n := by
  obtain ⟨b,ctrl⟩ := h.control a
  refine (ctrl.and (g (b+1))).mono ?_
  rintro i ⟨small,big⟩ n room y off
  have bound : b*({y} : Finset (T i).V).card < (T i).size := by
    rw [card_singleton,mul_one]
    exact big
  have low := small {y} bound
  rw [sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr off),
    Tree.mass,sum_singleton] at low
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (low.trans_le room))

#print axioms Hubs.degree

end Cut.MixSupply
