import Cut.SlicePath

/-!
Prescribe a whole batch in the root color class and then close it.
The hypothesis on the number of earlier neighbors refers to the
forced insertions only. The batch itself is checked simultaneously.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh Piles
open scoped Classical

variable {V : Type*} {R : Rooting V} {w x : V} {A H F B : Finset V} {χ : V → Bool}
    {S : ℤ} {final : Bool} {f g : V → Slot} {k b : ℕ}

theorem Placed.batch (p : Placed S R w x A χ final H f) (a : Large S)
    (pr : Compress.Proper R χ) (small : B ⊆ side A χ (χ R.root) \ H)
    (ok : Allowed R H B f g) (zone : ∀ v ∈ B, accepts S final (g v))
    (steps : Steps R b (H ∪ B) F) (bound : b ≤ 8) (bud : Budget R H k)
    (few : 2*((k : ℤ) + B.card) ≤ 10000000*mu S) :
    ∃ h, Set.EqOn h f (H : Set V) ∧ Set.EqOn h g (B : Set V) ∧
      Placed S R w x A χ final F h ∧ Budget R F (k+B.card) := by
  have sub : B ⊆ side A χ (χ R.root) := small.trans sdiff_subset
  have dis : Disjoint H B :=
    disjoint_right.mpr (fun _ hv => (mem_sdiff.mp (small hv)).2)
  obtain ⟨l,u,v,t⟩ := p.toClean.extend (single_side pr sub) dis ok
  have r := p.keep subset_union_left u t (by
    intro z hz no
    have mem := (mem_union.mp hz).resolve_left no
    rw [v mem]
    exact .inr ⟨sub mem,zone _ mem⟩)
  have cost := steps.budget (bud.enlarge subset_union_left (card_union_le H B))
  have size := cost.size
  obtain ⟨h,fixed,q⟩ := r.close steps a bound (by omega)
  exact ⟨h,fun _ e => (fixed (mem_union_left _ e)).trans (u e),
    fun _ e => (fixed (mem_union_right _ e)).trans (v e),q,cost⟩

theorem Placed.neighbor (p : Placed S R w x A χ final H f) (z : Path R w x χ)
    (old : Closed R H) (i : V) (hi : i ∈ side A χ (χ R.root)) (no : i ∉ H) :
    ∃ r, Heavy.Near S r ∧ r.depth%24 = 0 ∧ ∀ y ∈ near R H i, f y = r := by
  by_cases e : (near R H i).Nonempty
  · obtain ⟨y,hy⟩ := e
    obtain ⟨m,adj⟩ := mem_near.mp hy
    have ne : χ y ≠ χ R.root :=
      fun h => different z.proper adj ((side_mem.mp hi).2.trans h.symm)
    have h := p.other z.color m ne
    exact ⟨_,h.1,h.2,fun v hv => congrArg f (one_neighbor old no hv hy)⟩
  exact ⟨⟨true,0⟩,⟨rfl,.inl rfl⟩,rfl,fun y hy => (e ⟨y,hy⟩).elim⟩

end Cut.Slice
