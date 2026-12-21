import Cut.MixSelectGroup

/-!
For each underlying entry count all of its uses, before splitting
them into individual and grouped uses. Within a proposal different
requests have disjoint underlying entries.
-/

namespace Cut.MixSelect.Rows
open MixMenu Pick Finset
open scoped Classical
noncomputable section

variable {V G R : Type*} [DecidableEq V] [Fintype G]
    (P : Rows (V ⊕ G) R) (groups : G → Finset V)

def entries : V ⊕ G → Finset V
  | .inl v => {v}
  | .inr g => groups g

def covered (e : R) := (P.row e).biUnion (entries groups)

def Clean := ∀ e ∈ P.rows, ∀ u ∈ P.row e, ∀ w ∈ P.row e, u ≠ w →
  Disjoint (entries groups u) (entries groups w)

def containing (v : V) := univ.filter (fun g => v ∈ groups g)

theorem covered_iff {e : R} {v : V} :
    v ∈ P.covered groups e ↔ Sum.inl v ∈ P.row e ∨
      ∃ g ∈ containing groups v, Sum.inr g ∈ P.row e := by
  constructor
  · intro h
    obtain ⟨x,hx,m⟩ := mem_biUnion.mp h
    cases x with
    | inl z =>
      obtain rfl := mem_singleton.mp m
      exact .inl hx
    | inr g => exact .inr ⟨g,mem_filter.mpr ⟨mem_univ _,m⟩,hx⟩
  rintro (h|⟨g,m,h⟩)
  · exact mem_biUnion.mpr ⟨_,h,mem_singleton_self _⟩
  exact mem_biUnion.mpr ⟨_,h,(mem_filter.mp m).2⟩

theorem single_charge (clean : P.Clean groups) {e : R} (he : e ∈ P.rows) (v : V) :
    hit (v ∈ P.covered groups e) = hit (Sum.inl v ∈ P.row e) +
      ∑ g ∈ containing groups v, hit (Sum.inr g ∈ P.row e) := by
  by_cases a : Sum.inl v ∈ P.row e
  · have zero (g) (hg : g ∈ containing groups v) : Sum.inr g ∉ P.row e :=
      fun h => disjoint_left.mp (clean e he _ a _ h Sum.inl_ne_inr)
        (mem_singleton_self _) (mem_filter.mp hg).2
    rw [hit_true ((P.covered_iff groups).mpr (.inl a)),hit_true a,
      sum_eq_zero fun g m => hit_false (zero _ m),add_zero]
  rw [hit_false a,zero_add]
  by_cases b : v ∈ P.covered groups e
  · obtain ⟨g,m,h⟩ := ((P.covered_iff groups).mp b).resolve_left a
    rw [sum_eq_single_of_mem g m,hit_true h,hit_true b]
    intro i hi ne
    exact hit_false fun z => disjoint_left.mp (clean e he _ z _ h
      (fun eq => ne (Sum.inr.inj eq))) (mem_filter.mp hi).2 (mem_filter.mp m).2
  rw [hit_false b]
  exact (sum_eq_zero fun i hi => hit_false fun z =>
    b ((P.covered_iff groups).mpr (.inr ⟨i,hi,z⟩))).symm

omit [Fintype G] in
theorem demand_eq (z : V ⊕ G) :
    P.demand z = ∑ e ∈ P.rows, P.w e * hit (z ∈ P.row e) := by
  rw [demand,through,sum_filter]
  exact sum_congr rfl fun e _ => by by_cases h : z ∈ P.row e <;> simp [h]

theorem charge (clean : P.Clean groups) (v : V) :
    P.demand (.inl v) + (∑ g ∈ containing groups v, P.demand (.inr g)) =
      P.total (fun e => hit (v ∈ P.covered groups e)) := by
  simp_rw [demand_eq]
  rw [sum_comm (s := containing groups v),← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  dsimp only
  rw [P.single_charge groups clean he,mul_add,mul_sum]

#print axioms charge

end
end Cut.MixSelect.Rows
