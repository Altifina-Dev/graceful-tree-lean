import Cut.SliceCosts
import Cut.SliceClose

/-!
Extending a partial labeling by an independent set. Each new edge
has a unique new endpoint. Thus the new comparisons need only use
the old neighbors of each added vertex.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh
open scoped Classical

variable {V : Type*}

structure Clean (R : Rooting V) (H : Finset V) (f : V → Slot) : Prop where
  labels : Set.InjOn f (H : Set V)
  lengths : Set.InjOn (edgeCost R f) (arcs R H : Set V)

def Apart (R : Rooting V) (B : Finset V) :=
  ∀ x ∈ B, ∀ y ∈ B, ¬ R.graph.Adj x y

structure Allowed (R : Rooting V) (H B : Finset V) (f g : V → Slot) : Prop where
  labels : Set.InjOn g (B : Set V)
  fresh : ∀ x ∈ B, g x ∉ H.image f
  lengths : ∀ x ∈ B, ∀ y ∈ near R H x, cost (g x) (f y) ∉ (arcs R H).image (edgeCost R f)
  distinct : ∀ x ∈ B, ∀ y ∈ near R H x, ∀ u ∈ B, ∀ v ∈ near R H u,
    cost (g x) (f y) = cost (g u) (f v) → x = u ∧ y = v

variable {R : Rooting V} {H B : Finset V} {f g : V → Slot}

theorem old_cost (eq : Set.EqOn g f (H : Set V)) {v : V} (hv : v ∈ arcs R H) :
    edgeCost R g v = edgeCost R f v := by
  obtain ⟨p,_,q⟩ := mem_arcs.mp hv
  unfold edgeCost
  rw [eq p,eq q]

theorem decompose (a : Apart R B) {v : V} (hv : v ∈ arcs R (H ∪ B)) :
    v ∈ arcs R H ∨ ∃ x ∈ B, ∃ y ∈ near R H x, child R x y = v := by
  obtain ⟨p,q,r⟩ := mem_arcs.mp hv
  have adj := R.adj_parent q
  rcases mem_union.mp p with u|u
  · rcases mem_union.mp r with w|w
    · exact .inl (mem_arcs.mpr ⟨u,q,w⟩)
    refine .inr ⟨R.parent v,w,v,mem_near.mpr ⟨u,adj.symm⟩,?_⟩
    have ne : R.parent (R.parent v) ≠ v := by
      intro e
      have t := R.fall _ (R.ne_root adj.ne.symm e)
      rw [e] at t
      exact t.not_ge (R.fall v q).le
    exact if_neg ne
  have w := (mem_union.mp r).resolve_right (fun m => a v u _ m adj)
  exact .inr ⟨v,u,R.parent v,mem_near.mpr ⟨w,adj⟩,if_pos rfl⟩

theorem Clean.extend (p : Clean R H f) (a : Apart R B) (d : Disjoint H B)
    (ok : Allowed R H B f g) :
    ∃ h, Set.EqOn h f (H : Set V) ∧ Set.EqOn h g (B : Set V) ∧ Clean R (H ∪ B) h := by
  let h (x) := if x ∈ H then f x else g x
  have old : Set.EqOn h f (H : Set V) := fun _ hx => if_pos hx
  have fresh : Set.EqOn h g (B : Set V) :=
    fun _ hx => if_neg (disjoint_right.mp d hx)
  refine ⟨h,old,fresh,?_,?_⟩
  · intro x hx y hy e
    rcases mem_union.mp hx with u|u <;> rcases mem_union.mp hy with v|v
    · exact p.labels u v ((old u).symm.trans (e.trans (old v)))
    · exact (ok.fresh _ v (mem_image.mpr ⟨_,u,(old u).symm.trans (e.trans (fresh v))⟩)).elim
    · exact (ok.fresh _ u (mem_image.mpr ⟨_,v,(old v).symm.trans (e.symm.trans (fresh u))⟩)).elim
    exact ok.labels u v ((fresh u).symm.trans (e.trans (fresh v)))
  have add (x) (hx : x ∈ B) (y) (hy : y ∈ near R H x) :
      edgeCost R h (child R x y) = cost (g x) (f y) := by
    obtain ⟨u,v⟩ := mem_near.mp hy
    rw [edge_child v,fresh hx,old u]
  intro i hi j hj e
  rcases decompose a hi with s|⟨x,u,y,v,rfl⟩ <;>
    rcases decompose a hj with t|⟨m,r,n,w,rfl⟩
  · rw [old_cost old s,old_cost old t] at e
    exact p.lengths s t e
  · rw [old_cost old s,add m r n w] at e
    exact (ok.lengths m r n w (mem_image.mpr ⟨_,s,e⟩)).elim
  · rw [add x u y v,old_cost old t] at e
    exact (ok.lengths x u y v (mem_image.mpr ⟨_,t,e.symm⟩)).elim
  rw [add x u y v,add m r n w] at e
  obtain ⟨rfl,rfl⟩ := ok.distinct x u y v m r n w e
  rfl

end Cut.Slice
