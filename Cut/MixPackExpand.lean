import Cut.MixPackOrder

/-!
The chosen objects decode to exactly one component and all its
individual numerical needs. In particular any multiple use of a
claimed entry inside a row would violate the packing assumptions.
-/

namespace Cut.MixSelect.Order
open MixMark MixMenu MixRepair LibraryAccess Finset
open scoped Classical
noncomputable section

variable {S C : Type*} [Fintype S] {u : S → ℤ} {M W : ℕ} {path : Bool} (w : 0 < W)
    [DecidableEq C] (q : Order C M W u)

abbrev get (v : Request C path M W u) := Rows.entries (uses path C M u w) v

theorem mem_entries {a : Number path M} {g : Group M W u} :
    Sum.inr a ∈ get (C := C) w (Sum.inr g) ↔ a.val ∈ g.claims := by
  change Sum.inr a ∈ ({g.low path C,g.high path C} : Finset _) ↔ _
  simp only [Group.low,Group.high,mem_insert,mem_singleton,Sum.inr.injEq,Group.claims]
  rw [← Subtype.val_inj,← Subtype.val_inj,g.label_val,g.fee_val]

theorem outside (g : Group M W u) {i : C} :
    Sum.inl i ∉ get (path := path) w (Sum.inr g) := by
  change Sum.inl i ∉ ({g.low path C,g.high path C} : Finset _)
  simp [Group.low,Group.high]

def expand (path : Bool) :=
  (q.pack path).biUnion (get w)

theorem expanded (v : q.Valid path) {a : Number path M} :
    Sum.inr a ∈ q.expand w path ↔ a.val ∈ q.need := by
  constructor
  · intro h
    obtain ⟨i,m,e⟩ := mem_biUnion.mp h
    rcases i with (i|b)|g
    · exact (Sum.inr_ne_inl (mem_singleton.mp e)).elim
    · obtain rfl := Sum.inr.inj (mem_singleton.mp e)
      exact (mem_sdiff.mp ((q.mem_label v).mp m)).1
    exact v.includePairs g ((q.mem_site g).mp m) ((mem_entries w).mp e)
  intro h
  by_cases a1 : a.val ∈ q.pairs.biUnion Group.claims
  · obtain ⟨g,m,b⟩ := mem_biUnion.mp a1
    exact mem_biUnion.mpr ⟨_,(q.mem_site g).mpr m,(mem_entries w).mpr b⟩
  exact mem_biUnion.mpr ⟨_,(q.mem_label v).mpr (mem_sdiff.mpr ⟨h,a1⟩),mem_singleton_self _⟩

@[simp] theorem expanded_id (i : C) :
    Sum.inl i ∈ q.expand w path ↔ i = q.component := by
  constructor
  · intro h
    obtain ⟨j,m,e⟩ := mem_biUnion.mp h
    rcases j with j|g
    · obtain rfl := mem_singleton.mp e
      exact (q.mem_component _).mp m
    exact (outside w _ e).elim
  rintro rfl
  exact mem_biUnion.mpr ⟨_,(q.mem_component _).mpr rfl,mem_singleton_self _⟩

theorem single_group (v : q.Valid path) {a : Object C path M} {g : Group M W u}
    (m : Sum.inl a ∈ q.pack path) (n : g ∈ q.pairs) :
    a ∉ get w (.inr g) := by
  cases a with
  | inl z => exact outside w _
  | inr z =>
    intro h
    exact (mem_sdiff.mp ((q.mem_label v).mp m)).2
      (mem_biUnion.mpr ⟨_,n,(mem_entries w).mp h⟩)

theorem clean (v : q.Valid path) {i j : Request C path M W u}
    (m : i ∈ q.pack path) (n : j ∈ q.pack path) (ne : i ≠ j) :
    Disjoint (get w i) (get w j) := by
  refine disjoint_left.mpr fun x a b => ?_
  cases i with
  | inl u =>
    obtain rfl := mem_singleton.mp a
    cases j with
    | inl v => exact ne (congrArg Sum.inl (mem_singleton.mp b))
    | inr g => exact q.single_group w v m ((q.mem_site _).mp n) b
  | inr g =>
    cases j with
    | inl v' =>
      obtain rfl := mem_singleton.mp b
      exact q.single_group w v n ((q.mem_site _).mp m) a
    | inr h =>
      cases x with
      | inl _ => exact outside w _ a
      | inr z =>
        exact disjoint_left.mp (v.separate _ ((q.mem_site g).mp m) _ ((q.mem_site h).mp n)
          (fun e => ne (congrArg Sum.inr e))) ((mem_entries w).mp a) ((mem_entries w).mp b)

#print axioms expanded
#print axioms clean

end
end Cut.MixSelect.Order
