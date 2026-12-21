import Cut.MixSupplyReach

/-!
Propagate a small exceptional set only through nonhubs. First
remove the singleton leaves hanging from hubs, so that every
remaining contact with a hub is accounted for by a component
root or the parent of a hub.
-/

namespace Cut.MixSupply
open G57 Filter Finset
open scoped Classical

namespace Tree
variable (T : Tree)

def Zone (H : Finset T.V) (x : T.V) :=
  x ∉ H ∧ (x ∈ T.core ∨ T.R.parent x ∉ H)

noncomputable def shade (H : Finset T.V) (D : ℕ) : ℕ → Finset T.V
  | 0 => T.high D \ H
  | r+1 => (T.grow (shade H D r) ∪ T.roots H ∪ H.image T.R.parent) \ H

variable {T} {H : Finset T.V} {D r : ℕ} {x y : T.V}

theorem shade_off (T : Tree) (H : Finset T.V) (D r : ℕ) : Disjoint (T.shade H D r) H := by
  cases r <;> unfold shade <;> exact disjoint_left.mpr fun _ m => (mem_sdiff.mp m).2

theorem bright_step (zone : T.Zone H x) (ok : x ∉ T.shade H D (r+1))
    (e : x = y ∨ T.G.Adj x y) : T.Zone H y ∧ y ∉ T.shade H D r := by
  have far : x ∉ T.grow (T.shade H D r) ∪ T.roots H ∪ H.image T.R.parent :=
    fun m => ok (mem_sdiff.mpr ⟨m,zone.1⟩)
  have miss : y ∉ T.shade H D r := by
    intro hy
    refine far (mem_union_left _ (mem_union_left _ (mem_grow.mpr ?_)))
    rcases e with rfl|e
    · exact .inl hy
    exact .inr ⟨y,hy,e.symm⟩
  refine ⟨?_,miss⟩
  rcases e with rfl|e
  · exact zone
  rcases (T.neighbors.mp e).2 with p|p
  · refine ⟨?_,.inl (p ▸ T.parent_core)⟩
    intro hy
    have m : T.R.parent x ∈ H := p.symm ▸ hy
    exact far (mem_union_left _ (mem_union_right _
      (T.mem_roots.mpr ⟨zone.2.resolve_right (fun k => k m),zone.1,m⟩)))
  exact ⟨fun hy => far (mem_union_right _ (mem_image.mpr ⟨y,hy,p⟩)),
    .inr (by rw [p]; exact zone.1)⟩

theorem bright (zone : T.Zone H x) (ok : x ∉ T.shade H D r) : T.Clear H D r x := by
  induction r generalizing x with
  | zero =>
    intro y e
    cases e
    exact ⟨zone.1,le_of_not_gt fun h =>
      ok (mem_sdiff.mpr ⟨T.mem_high.mpr h,zone.1⟩)⟩
  | succ r ih =>
    intro y e
    cases e.flip with
    | step a b =>
      obtain ⟨z,k⟩ := bright_step zone ok (b.imp Eq.symm SimpleGraph.Adj.symm)
      exact ih z k y a.flip

theorem shade_step (T : Tree) (H : Finset T.V) (D r : ℕ) :
    (T.shade H D (r+1)).card ≤ (T.shade H D r).card + T.mass (T.shade H D r) +
      (T.roots H).card + H.card := by
  rw [shade]
  apply (card_le_card sdiff_subset).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (T.grow_size _) le_rfl)) card_image_le

end Tree

variable {T : Family} {H : Sets T}

theorem Sparse.shade (h : Sparse T H) (a : Mixed T)
    {f : ℕ → ℕ} (g : Grows f) (r : ℕ) :
    Tiny (orders T) (fun i => ((T i).shade (H i) (f i) r).card) := by
  induction r with
  | zero =>
    apply (high_tiny a g).mono
    exact Eventually.of_forall fun _ => card_le_card sdiff_subset
  | succ r ih =>
    have small := h.toHubs.off (fun i => (T i).shade (H i) (f i) r) ih
      (Eventually.of_forall fun _ => Tree.shade_off ..)
    exact (((ih.add small).add h.roots).add h.tiny).mono
      (Eventually.of_forall fun _ => Tree.shade_step ..)

theorem Sparse.clear (h : Sparse T H) (a : Mixed T) (s : Sets T)
    (many : Linear (orders T) (fun i => (s i).card))
    (zone : ∀ i, ∀ x ∈ s i, (T i).Zone (H i) x) (r : ℕ) :
    ∃ (D : ℕ) (u : Sets T), Linear (orders T) (fun i => (u i).card) ∧
      ∀ i, ∀ x ∈ u i, x ∈ s i ∧ (T i).Clear (H i) D r x := by
  let val (D i : ℕ) := s i \ (T i).shade (H i) D r
  have large (f : ℕ → ℕ) (g : Grows f) :
      Linear (orders T) (fun i => (val (f i) i).card) :=
    retain (s := s) (r := fun i => (T i).shade (H i) (f i) r) many (h.shade a g r)
  obtain ⟨D,good⟩ := fixed_cut (fun d i => (val d i).card) large
  refine ⟨D,val D,good,?_⟩
  intro i x hx
  obtain ⟨m,n⟩ := mem_sdiff.mp hx
  exact ⟨m,Tree.bright (zone i x m) n⟩

#print axioms Sparse.clear

end Cut.MixSupply
