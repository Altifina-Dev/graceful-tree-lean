import Cut.SliceFrame

/-!
Switching the orientation of a recorded pair cannot produce a
second copy of the same edge. Mapping the pairs to children
therefore gives exactly the unpaid entries of the length list.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh List
open Boundary (vertices)
open scoped Classical

variable {V : Type*} [Fintype V] {R : Rooting V} {H : Finset V} {χ : V → Bool}

theorem links_clean (R : Rooting V) (H : Finset V) : (links R H).Nodup := by
  apply nodup_flatMap.mpr
  constructor
  · intro x _
    cases earlier R H x <;> simp
  refine (nodup_iff_pairwise_ne.mp (nodup_toList _)).imp ?_
  intro x y ne z hx hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,e⟩ := List.mem_map.mp hy
  exact ne (Subtype.ext (Prod.mk.inj e).1.symm)

theorem pairs_clean (p : Closed R H) (χ : V → Bool) : (pairs R H χ).Nodup := by
  refine nodup_append.mpr ⟨links_clean _ _,(nodup_toList _).map ?_,?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ e
    exact Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Subtype.ext (Prod.mk.inj e).2)
  intro x hx y hy e
  obtain ⟨⟨u,v⟩,_,rfl⟩ := List.mem_map.mp hy
  subst x
  exact v.property ((mem_links p u v).mp hx).2.1

noncomputable def key (R : Rooting V) (e : V × V) := child R e.1 e.2

theorem different_keys (p : Closed R H) (χ : V → Bool) :
    ((pairs R H χ).map (key R)).Nodup := by
  apply (pairs_clean p χ).map_on
  rintro ⟨i,j⟩ hij ⟨u,v⟩ huv e
  obtain ⟨hi,a,l⟩ := (mem_pairs p χ i j).mp hij
  obtain ⟨hu,b,m⟩ := (mem_pairs p χ u v).mp huv
  have no (x : i = v) (y : j = u) : False := by
    obtain rfl := x
    obtain rfl := y
    have := (l.resolve_left hu).1
    have := (m.resolve_left hi).2
    simp_all
  change child R i j = child R u v at e
  rcases child_choice a with ⟨s,t⟩|⟨s,t⟩ <;>
    rcases child_choice b with ⟨r,q⟩|⟨r,q⟩ <;> rw [s,r] at e
  · exact Prod.ext e (t.symm.trans ((congrArg R.parent e).trans q))
  · exact (no e (t.symm.trans ((congrArg R.parent e).trans q))).elim
  · exact (no (t.symm.trans ((congrArg R.parent e).trans q)) e).elim
  exact Prod.ext (t.symm.trans ((congrArg R.parent e).trans q)) e

omit [Fintype V] in
theorem child_of_parent {v : V} (ne : v ≠ R.root) :
    child R v (R.parent v) = v ∧ child R (R.parent v) v = v := by
  refine ⟨if_pos rfl,if_neg ?_⟩
  intro e
  have t := R.fall _ (R.ne_root (R.adj_parent ne).ne.symm e)
  rw [e] at t
  exact t.not_ge (R.fall v ne).le

noncomputable def paid (R : Rooting V) (H : Finset V) := insert R.root (arcs R H)

theorem mem_keys (p : Closed R H) (pr : Compress.Proper R χ) (z : V) :
    z ∈ (pairs R H χ).map (key R) ↔ z ∉ paid R H := by
  rw [paid,mem_insert,mem_arcs]
  constructor
  · intro m
    obtain ⟨⟨x,y⟩,ij,rfl⟩ := List.mem_map.mp m
    obtain ⟨no,e,_⟩ := (mem_pairs p χ x y).mp ij
    unfold key
    rcases child_choice e with ⟨u,v⟩|⟨u,v⟩
    · rw [u]
      exact not_or.mpr ⟨R.ne_root e.ne v,fun h => no h.1⟩
    rw [u,v]
    exact not_or.mpr ⟨R.ne_root e.ne.symm v,fun h => no h.2.2⟩
  intro h
  obtain ⟨ne,both⟩ := not_or.mp h
  have adj := R.adj_parent ne
  obtain ⟨a,b⟩ := child_of_parent ne
  by_cases hx : z ∈ H
  · exact List.mem_map.mpr ⟨(R.parent z,z),(mem_pairs p χ _ _).mpr
      ⟨fun m => both ⟨hx,ne,m⟩,adj.symm,.inl hx⟩,b⟩
  by_cases hy : R.parent z ∈ H
  · exact List.mem_map.mpr ⟨(z,R.parent z),(mem_pairs p χ _ _).mpr
      ⟨hx,adj,.inl hy⟩,a⟩
  have e := pr _ ne
  cases v : χ z
  · exact List.mem_map.mpr ⟨(z,R.parent z),(mem_pairs p χ _ _).mpr
      ⟨hx,adj,.inr ⟨v,by rw [e,v]; rfl⟩⟩,a⟩
  exact List.mem_map.mpr ⟨(R.parent z,z),(mem_pairs p χ _ _).mpr
    ⟨hy,adj.symm,.inr ⟨by rw [e,v]; rfl,v⟩⟩,b⟩

end Cut.Slice
