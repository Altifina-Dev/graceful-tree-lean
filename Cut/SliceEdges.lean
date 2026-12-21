import G57.SkeletonRoot

/-!
For a partial placement count edges by their child endpoints.
Forcing a vertex with at least two earlier neighbors pays for
the vertex twice. The budget of an initial set can therefore be
kept through arbitrarily many closure steps.
-/

namespace Cut.Slice

open G57 Finset
open scoped Classical

variable {V : Type*}

noncomputable def near (R : Rooting V) (H : Finset V) (x : V) :=
  H.filter (R.graph.Adj x)

def Closed (R : Rooting V) (H : Finset V) :=
  ∀ x, x ∉ H → (near R H x).card ≤ 1

noncomputable def arcs (R : Rooting V) (H : Finset V) :=
  H.filter (fun v => v ≠ R.root ∧ R.parent v ∈ H)

def Budget (R : Rooting V) (H : Finset V) (k : ℕ) :=
  2*H.card ≤ 2*k + (arcs R H).card

variable {R : Rooting V} {H F : Finset V} {x y : V} {k : ℕ}

theorem mem_near : y ∈ near R H x ↔ y ∈ H ∧ R.graph.Adj x y := mem_filter

theorem mem_arcs : y ∈ arcs R H ↔ y ∈ H ∧ y ≠ R.root ∧ R.parent y ∈ H := mem_filter

theorem arcs_sub (R : Rooting V) (H : Finset V) : arcs R H ⊆ H := filter_subset _ _

theorem arcs_mono (R : Rooting V) (h : H ⊆ F) : arcs R H ⊆ arcs R F := by
  intro v hv
  obtain ⟨a,b,c⟩ := mem_arcs.mp hv
  exact mem_arcs.mpr ⟨h a,b,h c⟩

theorem Budget.size (h : Budget R H k) : H.card ≤ 2*k := by
  have := card_le_card (arcs_sub R H)
  unfold Budget at h
  omega

theorem Budget.enlarge (h : Budget R H k) (s : H ⊆ F) {m : ℕ}
    (few : F.card ≤ H.card + m) : Budget R F (k+m) := by
  have := card_le_card (arcs_mono R s)
  unfold Budget at *
  omega

noncomputable def child (R : Rooting V) (x y : V) := if R.parent x = y then x else y

theorem child_choice (h : R.graph.Adj x y) :
    (child R x y = x ∧ R.parent x = y) ∨ (child R x y = y ∧ R.parent y = x) := by
  unfold child
  split
  next e => exact .inl ⟨rfl,e⟩
  next e => exact .inr ⟨rfl,(R.adj_iff.mp h).2.resolve_left e⟩

theorem child_inj (R : Rooting V) (x : V) :
    Set.InjOn (child R x) {v | R.graph.Adj x v} := by
  intro u hu v hv e
  have a : R.graph.Adj x u := hu
  have b : R.graph.Adj x v := hv
  rcases child_choice a with ⟨p,h⟩|⟨p,h⟩ <;> rcases child_choice b with ⟨q,g⟩|⟨q,g⟩
  · exact h.symm.trans g
  · exact (b.ne (p.symm.trans (e.trans q))).elim
  · exact (a.ne (q.symm.trans (e.symm.trans p))).elim
  exact p.symm.trans (e.trans q)

theorem new_edge (hx : x ∉ H) (hy : y ∈ near R H x) :
    child R x y ∈ arcs R (insert x H) \ arcs R H := by
  obtain ⟨a,b⟩ := mem_near.mp hy
  rw [mem_sdiff,mem_arcs,mem_arcs]
  rcases child_choice b with ⟨p,e⟩|⟨p,e⟩
  · rw [p,e]
    exact ⟨⟨mem_insert_self _ _,R.ne_root b.ne e,mem_insert_of_mem a⟩,fun h => hx h.1⟩
  rw [p,e]
  exact ⟨⟨mem_insert_of_mem a,R.ne_root b.ne.symm e,mem_insert_self _ _⟩,
    fun h => hx h.2.2⟩

theorem arcs_growth (R : Rooting V) (hx : x ∉ H) :
    (arcs R H).card + (near R H x).card ≤ (arcs R (insert x H)).card := by
  have inj : Set.InjOn (child R x) (near R H x : Set V) :=
    fun _ hu _ hv => child_inj R x (mem_near.mp hu).2 (mem_near.mp hv).2
  have sub : (near R H x).image (child R x) ⊆ arcs R (insert x H) \ arcs R H :=
    image_subset_iff.mpr (fun _ h => new_edge hx h)
  have := card_le_card sub
  rw [card_image_of_injOn inj,card_sdiff_of_subset (arcs_mono R (subset_insert x H))] at this
  have := card_le_card (arcs_mono R (subset_insert x H))
  omega

end Cut.Slice
