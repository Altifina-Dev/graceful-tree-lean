import Cut.MixCloseBase

/-!
Arcs are indexed by child vertices. Inserting a vertex adds exactly
one such index per earlier neighbor, regardless of the orientation
of the inserted edges.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen Finset
open scoped Classical
noncomputable section

variable {T : Tree} {P Q : Finset T.V} {x y : T.V} {B C D : Board T}

theorem mem_earlier :
    y ∈ near T.R P x ↔ y ∈ P ∧ T.G.Adj x y := by
  rw [mem_near,T.based.graph]

theorem near_degree (T : Tree) (P : Finset T.V) (x : T.V) :
    (near T.R P x).card ≤ T.G.degree x := by
  rw [← T.G.card_neighborFinset_eq_degree]
  exact card_le_card fun _ h => (T.G.mem_neighborFinset _ _).mpr (mem_earlier.mp h).2

theorem near_sub (sub : P ⊆ Q) (x : T.V) : near T.R P x ⊆ near T.R Q x :=
  fun _ h => mem_near.mpr ⟨sub (mem_near.mp h).1,(mem_near.mp h).2⟩

theorem child_unique (T : Tree) (P : Finset T.V) (x : T.V) :
    Set.InjOn (child T.R x) (near T.R P x) :=
  fun _ hu _ hv => child_inj T.R x (mem_near.mp hu).2 (mem_near.mp hv).2

theorem arcs_insert (hx : x ∉ P) :
    arcs T.R (insert x P) = arcs T.R P ∪ (near T.R P x).image (child T.R x) := by
  have alone : Apart T.R {x} := by
    intro i hi j hj
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
    exact fun a => a.ne rfl
  refine Subset.antisymm ?_ (union_subset (arcs_mono T.R (subset_insert x P)) ?_)
  · intro v hv
    rw [← union_singleton] at hv
    rcases decompose alone hv with h|⟨u,hu,t⟩
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_image.mpr ((mem_singleton.mp hu) ▸ t))
  · exact image_subset_iff.mpr (fun _ m => (mem_sdiff.mp (new_edge hx m)).1)

theorem arcs_apart (hx : x ∉ P) :
    Disjoint (arcs T.R P) ((near T.R P x).image (child T.R x)) := by
  apply disjoint_right.mpr
  intro v m
  obtain ⟨u,hu,rfl⟩ := mem_image.mp m
  exact (mem_sdiff.mp (new_edge hx hu)).2

theorem arcs_count (hx : x ∉ P) :
    (arcs T.R (insert x P)).card = (arcs T.R P).card + (near T.R P x).card := by
  rw [arcs_insert hx,card_union_of_disjoint (arcs_apart hx),card_image_of_injOn (child_unique ..)]

theorem arcs_all (T : Tree) : arcs T.R univ = univ.erase T.R.root := by
  ext
  simp [mem_arcs]

theorem arcs_size (T : Tree) : (arcs T.R univ).card = T.size-1 := by
  rw [arcs_all,card_erase_of_mem (mem_univ _),card_univ]
  rfl

theorem Board.Extends.refl (B : Board T) : B.Extends B := ⟨Subset.rfl,fun _ _ => rfl⟩

theorem Board.Extends.trans (a : D.Extends C) (b : C.Extends B) : D.Extends B :=
  ⟨b.1.trans a.1,fun _ h => (a.2 (b.1 h)).trans (b.2 h)⟩

theorem Board.Extends.labels (a : C.Extends B) : B.labels ⊆ C.labels := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨_,a.1 hv,a.2 hv⟩

theorem Board.Extends.paid (a : C.Extends B) : B.paid ⊆ C.paid := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨_,arcs_mono T.R a.1 hv,old_fee a.2 hv⟩

#print axioms arcs_count

end
end Cut.MixClose
