import Cut.MixSupplyPathRuns
import Cut.MixSupply

/-!
The degree-two runs are disjoint, including their lower site and
excluding their upper site. Their internal vertices account for
the entire core outside the chosen sites.
-/

namespace Cut.MixSupply
open G57 Finset Filter
open scoped Classical

namespace Tree
variable (T : Tree)

noncomputable def strip (x : T.V) := (range (T.run x)).image (fun i => T.up x (i+1))

theorem mem_strip {x y : T.V} :
    y ∈ T.strip x ↔ ∃ i < T.run x, T.up x (i+1) = y := by
  simp [strip]

theorem strip_card {x : T.V} (hx : x ∈ T.sites) : (T.strip x).card = T.run x := by
  apply Eq.trans _ (card_range _)
  apply card_image_of_injOn
  intro i hi j hj e
  exact Nat.succ.inj (T.unique_run hx hx (mem_range.mp hi) (mem_range.mp hj) e).2

theorem strip_apart : (T.sites : Set T.V).PairwiseDisjoint T.strip := by
  intro x hx y hy ne
  apply disjoint_left.mpr
  intro z a b
  obtain ⟨i,hi,e⟩ := T.mem_strip.mp a
  obtain ⟨j,hj,f⟩ := T.mem_strip.mp b
  exact ne (T.unique_run hx hy hi hj (e.trans f.symm)).1

theorem strips : T.sites.biUnion T.strip = T.lane := by
  ext y
  rw [mem_biUnion]
  constructor
  · rintro ⟨x,_,h⟩
    obtain ⟨i,hi,rfl⟩ := T.mem_strip.mp h
    exact T.active x i hi
  intro hy
  obtain ⟨x,hx,p⟩ := T.run_cover hy
  exact ⟨x,hx,T.mem_strip.mpr p⟩

theorem strip_total : ∑ x ∈ T.sites, T.run x = T.lane.card := by
  rw [← T.strips,card_biUnion T.strip_apart]
  exact sum_congr rfl fun _ hx => (T.strip_card hx).symm

theorem internal {x y : T.V} (i : ℕ) (h : i < T.run x) :
    T.G.Adj (T.up x (i+1)) y ↔ y = T.up x i ∨ y = T.up x (i+2) := by
  have lane := T.active x i h
  have nr : T.up x (i+1) ≠ T.R.root := fun g =>
    (mem_sdiff.mp lane).2 (g.symm ▸ T.root_site)
  have prev : T.G.Adj (T.up x (i+1)) (T.up x i) := by
    have r : T.up x i ≠ T.R.root := by
      intro e
      exact nr (by rw [T.up_succ,e,T.R.fixed])
    rw [T.up_succ]
    exact (T.based.adj r).symm
  have next : T.G.Adj (T.up x (i+1)) (T.up x (i+2)) := by
    rw [T.up_succ x (i+1)]
    exact T.based.adj nr
  constructor
  · intro edge
    rcases (T.neighbors.mp edge).2 with e|e
    · exact .inr (e.symm.trans (T.up_succ x (i+1)).symm)
    exact .inl (T.down_unique nr (T.path_degree lane).1.le e (T.up_succ x i).symm)
  rintro (rfl|rfl)
  · exact prev
  exact next

end Tree

theorem Paths.mobile {T : Family} (p : Paths T) (a : Mixed T) :
    Linear (orders T) (fun i => (T i).lane.card) := retain a.inner p.sites

#print axioms Tree.strip_total
#print axioms Tree.internal
#print axioms Paths.mobile

end Cut.MixSupply
