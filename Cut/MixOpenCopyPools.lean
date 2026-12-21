import Cut.MixOpenCopyPairs

/-!
Select root exchanges, leaf exchanges and windows from mutually
disjoint sets of copies. Vertices from two different intact
subtrees cannot coincide or be adjacent.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case)
open scoped Classical
noncomputable section

variable {T : Tree} {F : Board T} {C U m A B : Finset T.V} {k w n l : ℕ}
    {p : Fin k × (Fin k → Fin k)} {v : T.V → T.V} {r : Fin w → T.V}

theorem Intact.candidates (h : Intact F m C U p) (e : Leaves T C v)
    (a : A ⊆ C) (b : B ⊆ C) (dis : Disjoint A B)
    (mem : ∀ i, r i ∈ C \ (A ∪ B)) :
    Candidates F m (.copy (rootCount p)) (pair T (fun i => v (r i))) A (B.image v) := by
  let f (x : T.V) := if x ∈ A then x else v x
  have inside (x) (hx : x ∈ A ∪ B) : f x ∈ T.subtree x := by
    unfold f
    split
    · exact T.mem_subtree.mpr .self
    exact e.inside _ (union_subset a b hx)
  have pick (x) (hx : x ∈ A ∪ B.image v) : ∃ y ∈ A ∪ B, f y = x := by
    rcases mem_union.mp hx with g|g
    · exact ⟨_,mem_union_left _ g,if_pos g⟩
    obtain ⟨i,m,rfl⟩ := mem_image.mp g
    exact ⟨_,mem_union_right _ m,if_neg (disjoint_right.mp dis m)⟩
  refine ⟨fun _ m => h.exchange (a m),?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,m,rfl⟩ := mem_image.mp hx
    have old := b m
    apply Candidate.no_contact h.off (h.free _ old (e.inside _ old)) _
      (T.mem_leaf.mp (e.leaf _ old))
    intro y ed
    rw [← (leaf_adj (e.leaf _ old)).mp ed]
    exact h.free _ old (e.parent _ old)
  · apply disjoint_left.mpr
    intro x hx m
    obtain ⟨y,hy,rfl⟩ := mem_image.mp m
    exact T.mem_core.mp (T.mem_roots.mp (T.mem_copies.mp (h.good (a hx))).1).1
      (T.mem_leaf.mp (e.leaf _ (b hy)))
  · intro x hx y hy adj
    obtain ⟨i,m,rfl⟩ := pick _ hx
    obtain ⟨j,o,rfl⟩ := pick _ hy
    have eq := h.one (union_subset a b m) (inside _ m) (union_subset a b o)
      (inside _ o) (.inr adj)
    exact adj.ne (congrArg f eq)
  intro x hx i j
  obtain ⟨l,m,rfl⟩ := pick _ hx
  obtain ⟨u,n⟩ := mem_sdiff.mp (mem i)
  have s : pair T (fun i => v (r i)) i j ∈ T.subtree (r i) := by
    unfold pair
    split
    · exact e.parent _ u
    exact e.inside _ u
  have far := h.one (union_subset a b m) (inside _ m) u s
  exact ⟨fun g => n (far (.inl g) ▸ m),fun g => n (far (.inr g) ▸ m)⟩

theorem copy_pools (off : Disjoint m F.P) (root : T.R.root ∈ U) (sites : U ⊆ F.P)
    (good : C ⊆ T.copies U) (sh : ∀ x ∈ C, T.shape x p)
    (lab : Set.InjOn F.p F.P) (owners : Suppliers F C n)
    (many : w+8*l+1+(mᶜ).card ≤ C.card) :
    1 ≤ rootCount p ∧ ∃ u v, Template F m false w (k+1) n u ∧
      Trades F m (.copy (rootCount p)) u l v := by
  obtain ⟨B,sub,sz,free⟩ := intact good many
  have h : Intact F m B U p :=
    ⟨root,sites,sub.trans good,fun _ e => sh _ (sub e),free,off⟩
  have pos := card_pos.mp (by omega : 0 < B.card)
  obtain ⟨x,hx⟩ := pos
  obtain ⟨v,e⟩ := common_leaf root h.good h.shape ⟨x,hx⟩
  obtain ⟨A,a,sa⟩ := exists_subset_card_eq (by omega : 4*l ≤ B.card)
  have := le_card_sdiff A B
  obtain ⟨D,s,sd⟩ := exists_subset_card_eq (by omega : 4*l ≤ (B \ A).card)
  have d : D ⊆ B := s.trans sdiff_subset
  have dis := disjoint_right.mpr (fun x hx => (mem_sdiff.mp (s hx)).2)
  have := card_union_le A D
  have := le_card_sdiff (A ∪ D) B
  obtain ⟨r,inj,mem⟩ := take_indices ((Fintype.card_fin w).le.trans
    (by omega : w ≤ (B \ (A ∪ D)).card))
  have win := h.windows e inj (fun i => (mem_sdiff.mp (mem i)).1) lab (owners.sub sub)
  have pick := h.candidates e a d dis mem
  have one : Set.InjOn v D := fun _ p _ q eq =>
    h.one (d p) (e.inside _ (d p)) (d q) (e.inside _ (d q)) (.inl eq)
  obtain ⟨t,m⟩ := pick.trades sa.ge (by rw [card_image_of_injOn one,sd])
  exact ⟨(root_val root (h.good hx) (h.shape _ hx)).2,_,t,win.template,m⟩

#print axioms copy_pools

end
end Cut.MixOpen
