import Cut.MixOpenCopyPoint

/-!
A missing mobile vertex removes at most one copy. Every retained
copy meets the placed vertices exactly once, at the edge from its
root to its supplying site.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case)
open scoped Classical
noncomputable section

variable {T : Tree} {F : Board T} {C U m B : Finset T.V} {k d : ℕ}
    {p : Fin k × (Fin k → Fin k)} {x y a b : T.V}

theorem intact (good : C ⊆ T.copies U) (few : k+(mᶜ).card ≤ C.card) :
    ∃ B ⊆ C, k ≤ B.card ∧ ∀ x ∈ B, T.subtree x ⊆ m := by
  let bad (y) := C.filter fun x => y ∈ T.subtree x
  have one (y) : (bad y).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    obtain ⟨p,q⟩ := mem_filter.mp hx
    obtain ⟨u,v⟩ := mem_filter.mp hz
    exact T.unique_copy (good p) (good u) (T.mem_subtree.mp q) (T.mem_subtree.mp v)
  refine ⟨C \ (mᶜ).biUnion bad,sdiff_subset,?_,?_⟩
  · have cmp := card_biUnion_le_card_mul mᶜ bad 1 (fun _ _ => one _)
    rw [mul_one] at cmp
    have := le_card_sdiff ((mᶜ).biUnion bad) C
    omega
  intro x hx y hy
  obtain ⟨e,g⟩ := mem_sdiff.mp hx
  by_contra no
  exact g (mem_biUnion.mpr ⟨_,mem_compl.mpr no,mem_filter.mpr ⟨e,hy⟩⟩)

structure Intact (F : Board T) (m C U : Finset T.V) (p : Fin k × (Fin k → Fin k)) : Prop where
  root : T.R.root ∈ U
  sites : U ⊆ F.P
  good : C ⊆ T.copies U
  shape : ∀ x ∈ C, T.shape x p
  free : ∀ x ∈ C, T.subtree x ⊆ m
  off : Disjoint m F.P

namespace Intact
variable (h : Intact F m C U p)
include h

theorem site (hx : x ∈ C) : T.R.parent x ∈ F.P :=
  h.sites (T.mem_roots.mp (T.mem_copies.mp (h.good hx)).1).2.2

theorem base (hx : x ∈ C) : x ∈ m := h.free _ hx (T.mem_subtree.mpr .self)

theorem deg (hx : x ∈ C) (ha : a ∈ T.subtree x) : T.G.degree a ≤ k+1 := by
  have cap := copies_protected (K := k+1) h.root h.good (fun y hy => by
    obtain ⟨e,q⟩ := h.shape _ hy
    rw [Render.size (e := e) (p := p) q]
    exact Nat.lt_succ_self _)
  exact cap.small a (fun u => mem_reserve.mp u x hx (T.mem_subtree.mp ha))

theorem neighbor (hx : x ∈ C) (ha : a ∈ T.subtree x) (e : T.G.Adj a b) :
    b ∈ T.subtree x ∨ (a = x ∧ b = T.R.parent x) := by
  rcases (T.neighbors.mp e).2 with eq|eq
  · by_cases s : a = x
    · exact .inr ⟨s,by rw [← s,eq]⟩
    exact .inl (eq ▸ T.mem_subtree.mpr ((T.mem_subtree.mp ha).up s))
  exact .inl (child_under h.root (h.good hx) (eq.symm ▸ ha))

theorem touch (hx : x ∈ C) (ha : a ∈ T.subtree x) (hb : b ∈ F.P)
    (e : T.G.Adj a b) : a = x ∧ b = T.R.parent x :=
  (h.neighbor hx ha e).resolve_left (fun u => disjoint_left.mp h.off (h.free _ hx u) hb)

theorem one (hx : x ∈ C) (ha : a ∈ T.subtree x)
    (hy : y ∈ C) (hb : b ∈ T.subtree y) (e : a = b ∨ T.G.Adj a b) : x = y := by
  apply T.unique_copy (h.good hx) (h.good hy) _ (T.mem_subtree.mp hb)
  apply T.mem_subtree.mp
  rcases e with e|e
  · exact e ▸ ha
  exact (h.neighbor hx ha e).resolve_right (fun g =>
    disjoint_left.mp h.off (h.free _ hy hb) (g.2.symm ▸ h.site hx))

theorem exchange (hx : x ∈ C) : Candidate F m (rootCount p,true) x := by
  refine ⟨h.base hx,?_,(root_val h.root (h.good hx) (h.shape _ hx)).1,?_⟩
  · intro y e
    rcases h.neighbor hx (T.mem_subtree.mpr .self) e with u|⟨_,rfl⟩
    · exact .inl (h.free _ hx u)
    exact .inr (h.site hx)
  have no : x ≠ T.R.parent x := fun e => disjoint_left.mp h.off (h.base hx)
    (e.symm ▸ h.site hx)
  exact iff_of_true ⟨_,h.site hx,T.neighbors.mpr ⟨no,.inl rfl⟩⟩ rfl

end Intact

#print axioms Intact.exchange
#print axioms intact

end
end Cut.MixOpen
