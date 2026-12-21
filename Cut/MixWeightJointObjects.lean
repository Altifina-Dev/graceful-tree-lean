import Cut.MixWeightEdgeScope
import Cut.MixWeightTwoReadings

/-! A pending anchor is represented by its first label. A grouped
contact uses its own label. The joint estimates cover all different
representatives except a vertex together with its own contact. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def indexEvent (x : V) (j : ℤ) (z : Result V W) :=
  P.U.repr z.pending x = x ∧ z.label x = j

variable {x y : V} {j k : ℤ} {z : Result V W}

theorem index_vertex (h : P.indexEvent x j z) : P.vertexEvent x j z := by
  have b := P.U.repr_live z.pending x
  rw [h.1] at b
  exact ⟨b,h.2⟩

theorem label_index (h : P.labelEvent x j z) : P.indexEvent x j z :=
  ⟨P.U.repr_self h.1,h.2⟩

theorem pending_index {w : W} (h : P.pendingEvent w j z) : P.indexEvent (P.first w) j z :=
  ⟨by simp [first,P.U.repr_slot],h.2⟩

theorem contact_index {a : ℤ} (m : Edge.contact x a ∈ P.s) (h : P.vertexEvent x j z) :
    P.indexEvent x j z := by
  refine ⟨?_,h.2⟩
  have t := P.U.repr_live z.pending x
  exact P.contact_repr m t h.1 (P.U.repr_repr _ _)

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
variable {c : ℝ} (b : Rate P.d P.D (Fintype.card W) c)
include b

theorem joint_vertices (n : x ≠ y) (j k : ℤ) :
    prob P.repaired (fun z => P.indexEvent x j z ∧ P.indexEvent y k z) ≤ P.jointCost c := by
  apply P.readings b (a := .vertex x) (t := .vertex y) trivial trivial j k
  intro z _ h
  refine ⟨P.index_vertex h.1,P.index_vertex h.2,?_⟩
  simp [Reading.scope,Reading.source,h.1.1,h.2.1,n]

theorem joint_incidence {g : Edge V} (m : g ∈ P.s) (n : ∀ a, g ≠ .contact x a) (j k : ℤ) :
    prob P.repaired (fun z => P.vertexEvent x j z ∧ P.edgeEvent g k z) ≤ P.jointCost c := by
  apply P.readings b (a := .vertex x) (t := .edge g) trivial m j k
  intro z _ h
  exact ⟨h.1,h.2,P.vertex_edge_scope m h.1.1 h.2.1 n⟩

theorem joint_edges {g f : Edge V} (a : g ∈ P.s) (m : f ∈ P.s) (n : g ≠ f) (j k : ℤ) :
    prob P.repaired (fun z => P.edgeEvent g j z ∧ P.edgeEvent f k z) ≤ P.jointCost c := by
  apply P.readings b (a := .edge g) (t := .edge f) a m j k
  intro z _ h
  exact ⟨h.1,h.2,P.edge_scope a m h.1.1 h.2.1 n⟩

theorem equal_labels (n : x ≠ y) (j : ℤ) :
    prob P.repaired (fun z => P.vertexEvent x j z ∧ P.vertexEvent y j z) ≤ P.jointCost c := by
  apply P.readings b (a := .vertex x) (t := .vertex y) trivial trivial j j
  intro z hz h
  refine ⟨h.1,h.2,?_⟩
  simp only [Reading.scope,Reading.source,image_singleton]
  intro e
  exact P.different_labels (P.repaired_legal hz) h.1.1 h.2.1 n
    (singleton_inj.mp e) (h.1.2.trans h.2.2.symm)

#print axioms joint_vertices
#print axioms joint_incidence
#print axioms joint_edges
#print axioms equal_labels
end Plan

end Cut.MixWeight
