import Cut.MixGroupFinal

/-!
Pack each component request by replacing a set of disjoint contact
pairs by their group objects. The unpacked numerical entries are
unchanged. Grouping cannot increase the row size.
-/

namespace Cut.MixSelect
open MixMark MixMenu MixRepair Finset
open scoped Classical
noncomputable section

variable {S C : Type*} [Fintype S] {u : S → ℤ} {M W : ℕ} {path : Bool}

namespace Group

def claims (g : Group M W u) : Finset Asset := {.label g.y,.length g.d}

theorem claims_size (g : Group M W u) : g.claims.card = 2 := by simp [claims]

theorem claims_legal (g : Group M W u) : g.claims ⊆ numbers path M := by
  intro a ha
  rcases mem_insert.mp ha with rfl|e
  · have := g.labels
    exact mem_numbers.mpr ⟨g.y,by omega,this.2,.inl rfl⟩
  have := g.lengths
  exact mem_numbers.mpr ⟨g.d,by omega,this.2,.inr (.inl (mem_singleton.mp e))⟩

end Group

structure Order (C : Type*) (M W : ℕ) (u : S → ℤ) where
  component : C
  need : Finset Asset
  pairs : Finset (Group M W u)

namespace Order

variable (q : Order C M W u)

structure Valid (path : Bool) : Prop where
  subset : q.need ⊆ numbers path M
  includePairs : ∀ g ∈ q.pairs, g.claims ⊆ q.need
  separate : ∀ g ∈ q.pairs, ∀ h ∈ q.pairs, g ≠ h → Disjoint g.claims h.claims

def left := q.need \ q.pairs.biUnion Group.claims

abbrev Request (C : Type*) (path : Bool) (M W : ℕ) (u : S → ℤ) :=
  Object C path M ⊕ Group M W u

def individual (C : Type*) (path : Bool) (M W : ℕ) (u : S → ℤ) (a : Asset) :
    Request C path M W u := .inl (.inr (number path M a))

variable [DecidableEq C]

def pack (path : Bool) : Finset (Request C path M W u) :=
  insert (.inl (.inl q.component)) (q.left.image (individual C path M W u) ∪
    q.pairs.image Sum.inr)

theorem mem_label (v : q.Valid path) {a : Number path M} :
    Sum.inl (Sum.inr a) ∈ q.pack path ↔ a.val ∈ q.left := by
  simp [pack,individual]
  constructor
  · rintro ⟨b,hb,rfl⟩
    rwa [value_number (v.subset (mem_sdiff.mp hb).1)]
  intro m
  exact ⟨a.val,m,Subtype.ext (value_number a.property)⟩

@[simp] theorem mem_site (g : Group M W u) :
    Sum.inr g ∈ q.pack path ↔ g ∈ q.pairs := by simp [pack,individual]

@[simp] theorem mem_component (i : C) :
    Sum.inl (Sum.inl i) ∈ q.pack path ↔ i = q.component := by simp [pack,individual]

theorem size (v : q.Valid path) : (q.pack path).card ≤ q.need.card + 1 := by
  have dis : (q.pairs : Set (Group M W u)).PairwiseDisjoint Group.claims := by
    intro g a h b e
    exact v.separate g a h b e
  have sub : q.pairs.biUnion Group.claims ⊆ q.need := by
    intro a ha
    obtain ⟨g,m,h⟩ := mem_biUnion.mp ha
    exact v.includePairs g m h
  have eq := card_biUnion dis
  simp only [Group.claims_size,sum_const,smul_eq_mul] at eq
  have sz := card_le_card sub
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans ?_)) _)
  rw [left,card_sdiff_of_subset sub]
  omega

#print axioms size

end Order
end
end Cut.MixSelect
