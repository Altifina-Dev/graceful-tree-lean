import Cut.MixWeightObserve

/-! Distinct paid edges have distinct sets of numerical indices.
A vertex reading and a length can share their singleton index
only when the length is a contact at that vertex. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

open Windows

variable {V : Type*} [DecidableEq V]

theorem distinct_pair_single {x y : V} (h : x ≠ y) (a : V) :
    ({x,y} : Finset V) ≠ {a} := by
  intro e
  have one : x ∈ ({a} : Finset V) := e ▸ mem_insert_self _ _
  have two : y ∈ ({a} : Finset V) := e ▸ mem_insert_of_mem (mem_singleton_self _)
  exact h ((mem_singleton.mp one).trans (mem_singleton.mp two).symm)

theorem eq_pairs {x y u v : V} (h : x ≠ y) (e : ({x,y} : Finset V) = {u,v}) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have one : x ∈ ({u,v} : Finset V) := e ▸ mem_insert_self _ _
  have two : y ∈ ({u,v} : Finset V) := e ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [mem_insert,mem_singleton] at one two
  rcases one with a|a <;> rcases two with b|b
  · exact (h (a.trans b.symm)).elim
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨a,b⟩
  exact (h (a.trans b.symm)).elim

namespace Plan
variable {J C W : Type*} [Fintype V] [Fintype W] {path : Bool} (P : Plan V J C W path)
variable {x y u v : V} {σ : W → Bool}

theorem contact_repr {a : ℤ} (h : Edge.contact y a ∈ P.s)
    (b : P.U.Live σ x) (t : P.U.Live σ y)
    (e : P.U.repr σ x = P.U.repr σ y) : x = y := by
  by_contra n
  obtain ⟨k,w,i,j,_,g,_⟩ := P.U.same_repr b t n e
  have m := mem_contactsAt.mpr h
  rw [← g,P.order.free w j (Or.inl k)] at m
  exact notMem_empty _ m

theorem vertex_edge_scope {g : Edge V} (h : g ∈ P.s)
    (b : P.U.Live σ x) (t : P.U.Paid σ g)
    (n : ∀ a, g ≠ .contact x a) :
    (Reading.vertex x).scope P.U σ ≠ (Reading.edge g).scope P.U σ := by
  cases g with
  | mobile y v =>
    simp only [Reading.scope,Reading.source,image_insert,image_singleton]
    exact Ne.symm (distinct_pair_single
      (P.distinct_repr (x := y) (y := v) (Or.inl h) t.1 t.2) _)
  | contact y a =>
    simp only [Reading.scope,Reading.source,image_singleton]
    intro e
    have d := P.contact_repr h b t (singleton_inj.mp e)
    exact n a (by rw [d])

theorem mobile_eq {x y u v : V} (a : Edge.mobile x y ∈ P.s) (b : Edge.mobile u v ∈ P.s)
    (p : P.U.Paid σ (.mobile x y)) (q : P.U.Paid σ (.mobile u v))
    (e : ({P.U.repr σ x,P.U.repr σ y} : Finset V) = {P.U.repr σ u,P.U.repr σ v}) :
    Edge.mobile x y = .mobile u v := by
  have E : nextTo P.s x y := Or.inl a
  have F : nextTo P.s u v := Or.inl b
  rcases eq_pairs (P.distinct_repr E p.1 p.2) e with ⟨i,j⟩|⟨i,j⟩
  · have eq := P.edge_coords E F p.1 p.2 q.1 i j
    have ev := P.edge_coords (nextTo_swap E) (nextTo_swap F) p.2 p.1 q.2 j i
    rw [eq,ev]
  have eq := P.edge_coords E (nextTo_swap F) p.1 p.2 q.2 i j
  have ev := P.edge_coords (nextTo_swap E) F p.2 p.1 q.1 j i
  rw [eq,ev] at a
  exact (P.shape.oriented _ _ a b).elim

theorem edge_scope {g f : Edge V} (a : g ∈ P.s) (b : f ∈ P.s)
    (p : P.U.Paid σ g) (q : P.U.Paid σ f) (n : g ≠ f) :
    (Reading.edge g).scope P.U σ ≠ (Reading.edge f).scope P.U σ := by
  intro e
  apply n
  cases g with
  | mobile x y =>
    cases f with
    | mobile u v =>
      simp only [Reading.scope,Reading.source,image_insert,image_singleton] at e
      exact P.mobile_eq a b p q e
    | contact u c =>
      exact (P.vertex_edge_scope a q p (by simp) e.symm).elim
  | contact x c =>
    cases f with
    | mobile u v =>
      exact (P.vertex_edge_scope b p q (by simp) e).elim
    | contact y d =>
      simp only [Reading.scope,Reading.source,image_singleton] at e
      have g := P.contact_repr b p q (singleton_inj.mp e)
      subst y
      have cd := card_le_one.mp (P.order.contact x)
        c (mem_contactsAt.mpr a) d (mem_contactsAt.mpr b)
      rw [cd]

#print axioms edge_scope
#print axioms vertex_edge_scope
end Plan

end Cut.MixWeight
