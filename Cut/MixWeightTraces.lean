import Cut.MixWeightUnion

/-! A group and a pending anchor both use their first label as
representative. Record the contact exceptions by site. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def traces (i : C) : Finset (V ⊕ Edge V) :=
  (P.block i).disjSum (P.arcs i)

def shows : V ⊕ Edge V → ℤ → Result V W → Prop
  | .inl x => P.indexEvent x
  | .inr g => P.edgeEvent g

def AllowedPair (T : ℤ → Finset V) (a b : V ⊕ Edge V) :=
  a ≠ b ∧ (∀ x u, a = .inl x → b = .inr (.contact x u) → x ∈ T u) ∧
    ∀ x u, b = .inl x → a = .inr (.contact x u) → x ∈ T u

theorem mem_left {i : C} {x : V} :
    Sum.inl x ∈ P.traces i ↔ P.L.comp x = i := by
  simp [traces,P.mem_block]

theorem mem_right {i : C} {g : Edge V} :
    Sum.inr g ∈ P.traces i ↔ g ∈ P.s ∧ P.L.comp g.left = i := by
  simp [traces,P.mem_arcs]

theorem traces_bound {k : ℕ} (size : P.Bounded k) (i : C) :
    (P.traces i).card ≤ 2*k := by
  rw [traces,card_disjSum,two_mul]
  exact Nat.add_le_add (size i).1 (size i).2

def singleCost := 10/(P.d.H : ℝ) + 4*P.increase

theorem single_nonneg : 0 ≤ P.singleCost := by
  have := P.d.h
  have := P.increase_nonneg
  unfold singleCost
  positivity

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem single_trace (i : C) {a : V ⊕ Edge V} (ha : a ∈ P.traces i) (j : ℤ) :
    P.weight i (P.shows a j) ≤ P.singleCost := by
  cases a with
  | inl x =>
    apply le_trans (P.weight_mono _ (G := P.vertexEvent x j) (fun _ _ h => P.index_vertex h))
    apply le_trans (P.row_vertex i x j)
    have := P.d.h
    apply add_le_add _ (by linarith [P.increase_nonneg] : P.increase ≤ 4*P.increase)
    apply div_le_div_of_nonneg_right _ (by positivity)
    cases P.L.role x with
    | none => norm_num [Scheme.labelRate]
    | some q =>
      rw [Scheme.labelRate]
      linarith [(P.d.p.permitted P.d.val q).2]
  | inr g => exact P.row_edge i (P.mem_right.mp ha).1 j

theorem separate_trace {c : ℝ} (rate : Rate P.d P.D (Fintype.card W) c)
    (i : C) {a b : V ⊕ Edge V} (ha : a ∈ P.traces i) (hb : b ∈ P.traces i)
    (n : AllowedPair (fun _ => ∅) a b) (j k : ℤ) :
    P.weight i (fun z => P.shows a j z ∧ P.shows b k z) ≤ P.jointCost c := by
  rcases a with x|g <;> rcases b with y|f
  · exact P.row_vertices rate i (fun e => n.1 (congrArg Sum.inl e)) j k
  · have ne (u : ℤ) (e : f = .contact x u) :=
      notMem_empty x (n.2.1 x u rfl (congrArg Sum.inr e))
    apply le_trans _ (P.row_incidence rate i (P.mem_right.mp hb).1 ne j k)
    exact P.weight_mono _ (fun _ _ h => ⟨P.index_vertex h.1,h.2⟩)
  · have ne (u : ℤ) (e : g = .contact y u) :=
      notMem_empty y (n.2.2 y u rfl (congrArg Sum.inr e))
    apply le_trans _ (P.row_incidence rate i (P.mem_right.mp ha).1 ne k j)
    exact P.weight_mono _ (fun _ _ h => ⟨P.index_vertex h.2,h.1⟩)
  · exact P.row_edges rate i (P.mem_right.mp ha).1 (P.mem_right.mp hb).1
      (fun e => n.1 (congrArg Sum.inr e)) j k

#print axioms separate_trace
end Plan

end Cut.MixWeight
