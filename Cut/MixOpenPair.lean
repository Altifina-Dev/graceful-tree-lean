import Cut.MixOpenMarketReady

/-!
Select a child of each copy root. Each such child meets only
its own root among the selected pairs and meets no site.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

structure Pairs (T : Tree) (H C : Finset T.V) (g : T.V → T.V) : Prop where
  outer : Disjoint H C
  child : Disjoint H (C.image g)
  root : ∀ x ∈ C, T.R.parent x ∈ H
  grow : ∀ x ∈ C, T.R.parent (g x) = x
  inj : Set.InjOn g C
  above : ∀ {x}, x ∈ C → g x ∉ C
  right : ∀ {x y}, x ∈ C → y ∈ C → ¬ T.G.Adj x y
  site : ∀ {x y}, x ∈ H → y ∈ C → (T.G.Adj x y ↔ T.R.parent y = x)
  child_edge : ∀ {x y}, x ∈ C → y ∈ C → (T.G.Adj (g x) y ↔ x = y)
  clear_child : ∀ {x y}, x ∈ C → y ∈ H ∪ C.image g → ¬ T.G.Adj (g x) y

variable {T : Tree} {H C U : Finset T.V}

theorem pairs (r : T.R.root ∈ U) (good : C ⊆ T.copies U)
    (out : H ⊆ reserve T C) (sub : U ⊆ H) :
    ∃ g, Pairs T H C g := by
  have above (x) (hx : x ∈ C) := T.mem_roots.mp (T.mem_copies.mp (good hx)).1
  have site (x) (hx : x ∈ C) := sub (above x hx).2.2
  have off (x) (hx : x ∈ C) : x ∉ H :=
    fun m => mem_reserve.mp (out m) _ hx .self
  have pick (x) (hx : x ∈ C) : ∃ y, T.R.parent y = x := by
    have nr : x ≠ T.R.root := fun e => off x hx (e.symm ▸ sub r)
    have := T.degree_children nr
    have := T.mem_core.mp (above x hx).1
    obtain ⟨y,m⟩ := card_pos.mp (by omega : 0 < (T.down univ x).card)
    exact ⟨_,(T.mem_down.mp m).2⟩
  letI : Nonempty T.V := ⟨T.R.root⟩
  choose! g grow using pick
  have inside (x) (hx : x ∈ C) : g x ∈ T.subtree x :=
    child_under r (good hx) (by rw [grow _ hx]; exact T.mem_subtree.mpr .self)
  have no (x) (hx : x ∈ C) : g x ∉ H :=
    fun m => mem_reserve.mp (out m) _ hx (T.mem_subtree.mp (inside _ hx))
  have below (x) (hx : x ∈ C) : g x ∉ C := by
    intro m
    have u := site _ m
    rw [grow _ hx] at u
    exact off x hx u
  refine ⟨g,disjoint_right.mpr (fun x hx => off x hx),?_,site,grow,?_,
    fun hx => below _ hx,?_,?_,?_,?_⟩
  · apply disjoint_right.mpr
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact no _ hx
  · intro x hx y hy e
    exact (grow x hx).symm.trans ((congrArg T.R.parent e).trans (grow y hy))
  · intro x y hx hy e
    rcases (T.neighbors.mp e).2 with p|p
    · exact off y hy (p ▸ site x hx)
    exact off x hx (p ▸ site y hy)
  · intro x y hx hy
    rw [T.neighbors]
    have ne : x ≠ y := fun e => off y hy (e ▸ hx)
    refine ⟨fun h => h.2.resolve_left ?_,fun h => ⟨ne,.inr h⟩⟩
    intro e
    exact mem_reserve.mp (out hx) _ hy (T.mem_subtree.mp
      (child_under r (good hy) (by rw [e]; exact T.mem_subtree.mpr .self)))
  · intro x y hx hy
    rw [T.neighbors,grow x hx]
    exact ⟨fun h => h.2.resolve_right (fun p => no x hx (p ▸ site y hy)),
      fun h => ⟨fun e => below _ hx (e.symm ▸ hy),.inl h⟩⟩
  intro x y hx hy e
  rcases (T.neighbors.mp e).2 with p|p
  · rw [grow _ hx] at p
    subst y
    rcases mem_union.mp hy with m|m
    · exact off _ hx m
    obtain ⟨z,hz,rfl⟩ := mem_image.mp m
    exact below _ hz hx
  rcases mem_union.mp hy with m|m
  · exact mem_reserve.mp (out m) _ hx (T.mem_subtree.mp
      (child_under r (good hx) (by rw [p]; exact inside x hx)))
  obtain ⟨z,hz,rfl⟩ := mem_image.mp m
  rw [grow _ hz] at p
  exact below _ hx (p ▸ hz)

#print axioms pairs

end Cut.MixOpen
