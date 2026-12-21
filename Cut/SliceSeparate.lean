import Cut.SliceDeep

/-!
Repeatedly remove a deepest vertex carrying more than L surviving
descendants including itself. Its children can be separated into
blocks at once. Charge all these vertices only once.
-/

namespace Cut.Slice

open G57 Finset
open scoped Classical

variable {V : Type*} {R : Rooting V} {F : Finset V}

theorem separate (L : ℕ) {F : Finset V} (h : Stable R F) :
    ∃ (D : Finset V) (f : V → V), D ⊆ F ∧ D.card*(L+1) ≤ F.card ∧ Blocks R (F \ D) L f := by
  by_cases small : F.card ≤ L
  · obtain ⟨f,b⟩ := trivial_blocks R small
    exact ⟨∅,f,empty_subset _,by simp,by simpa using b⟩
  obtain ⟨x,hx,big,tiny⟩ := deepest h (lt_of_not_ge small)
  let B := branch R F x
  have xb : x ∈ B := mem_branch.mpr ⟨hx,.self⟩
  have sub : B ⊆ F := filter_subset _ _
  have less : (F \ B).card < F.card := by
    rw [card_sdiff_of_subset sub]
    have := card_pos.mpr (show B.Nonempty from ⟨x,xb⟩)
    have := card_le_card sub
    omega
  obtain ⟨D,f,d,p,a⟩ := separate L (h.remove x)
  obtain ⟨g,b⟩ := children h tiny
  have dis : Disjoint ((F \ B) \ D) (B.erase x) := by
    apply disjoint_left.mpr
    intro v hv m
    exact (mem_sdiff.mp (mem_sdiff.mp hv).1).2 (mem_erase.mp m).2
  have apart (v) (hv : v ∈ B.erase x) (m : R.parent v ∈ (F \ B) \ D) : False := by
    obtain ⟨e,z⟩ := mem_erase.mp hv
    obtain ⟨w,r⟩ := mem_branch.mp z
    exact (mem_sdiff.mp (mem_sdiff.mp m).1).2 (mem_branch.mpr ⟨h _ w,r.up e⟩)
  have other (v) (hv : v ∈ (F \ B) \ D) (m : R.parent v ∈ B.erase x) : False := by
    have e := (h.remove x) v (mem_sdiff.mp hv).1
    exact (mem_sdiff.mp e).2 (mem_erase.mp m).2
  obtain ⟨g',hg⟩ := a.merge b dis apart other
  refine ⟨insert x D,g',insert_subset hx (d.trans sdiff_subset),?_,?_⟩
  · have ne : x ∉ D := fun he => (mem_sdiff.mp (d he)).2 xb
    rw [card_insert_of_notMem ne,add_mul,one_mul]
    change D.card*(L+1) ≤ (F \ B).card at p
    rw [card_sdiff_of_subset sub] at p
    change L < B.card at big
    have := card_le_card sub
    omega
  have eq : F \ insert x D = ((F \ B) \ D) ∪ B.erase x := by
    ext v
    have ev : v ∈ D → v ∈ F ∧ v ∉ B := fun he => mem_sdiff.mp (d he)
    have sv : v ∈ B → v ∈ F := fun he => sub he
    simp only [mem_sdiff,mem_insert,mem_union,mem_erase]
    by_cases e : v = x
    · subst v
      tauto
    tauto
  rw [eq]
  exact hg
termination_by F.card
decreasing_by exact less

end Cut.Slice
