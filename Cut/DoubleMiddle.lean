import Cut.DoubleLift

/-!
Select the contracted edge. If the neighbor of u towards v has
no third neighbor, then u and v have a common neighbor of degree
two. We may then use a branch at either end.
-/

namespace Cut.Double

open G57 Finset List

universe u

variable {V : Type u} [Fintype V] {R : Rooting V} {a : V → Prop}
    {x y z e w u₀ v : V} {D P t : ℕ} {f : V → ℕ}

variable {A : Rooting V} {r : V → V} {g : V → ℕ}

structure Middle (R : Rooting V) (a : V → Prop) (u v w : V) : Prop where
  ne : u ≠ v
  apart : ¬R.graph.Adj u v
  left : R.graph.Adj u w
  right : R.graph.Adj w v
  only : ∀ x, R.graph.Adj w x → x = u ∨ x = v
  inactive : ¬a w

def Branch (R : Rooting V) (u w : V) :=
  ∃ e z, R.graph.Adj u e ∧ e ≠ w ∧ R.graph.Adj e z ∧ z ≠ u

theorem select (one : Root.Principle.{u}) (size : Root.Λ*Fintype.card V ≤ D)
    (large : 4*D < P) (ne : u₀ ≠ v) (eligible : Eligible R a u₀ v)
    (apart : ¬R.graph.Adj u₀ v) :
    Restored R a u₀ v D P ∨ ∃ w, Middle R a u₀ v w := by
  obtain ⟨A,root,graph⟩ := Rooting.exists_graph R.isTree v
  let e := A.parent u₀
  have ue : A.graph.Adj u₀ e := A.adj_parent (fun h => ne (h.trans root))
  have ev : e ≠ v := by
    intro he
    rw [graph,he] at ue
    exact apart ue
  by_cases next : ∃ z, A.graph.Adj e z ∧ z ≠ u₀ ∧ z ≠ v
  · obtain ⟨z,ez,zu,zv⟩ := next
    have b : Bridge A a u₀ v e z v :=
      ⟨root,ne,ne,ue,ez,ev,ev,zu,zv,zv,fun _ => rfl,fun hn => (hn rfl).elim⟩
    exact .inl (b.open_up one size large graph)
  have only (x) (hx : A.graph.Adj e x) : x = u₀ ∨ x = v := by
    by_cases h : x = u₀
    · exact .inl h
    · exact .inr (by by_contra ht; exact next ⟨x,hx,h,ht⟩)
  have he := A.adj_parent (x := e) (fun h => ev (h.trans root))
  have pe : A.parent e = v := (only _ he).resolve_left (back (show A.parent u₀ = e from rfl) ue.ne)
  rw [pe] at he
  rw [graph] at he ue only
  refine .inr ⟨e,ne,apart,ue,he,only,?_⟩
  intro act
  obtain ⟨z,ez,zu,zv⟩ := eligible e act ue.ne.symm ev
  exact zv ((only _ ez).resolve_left zu)

namespace Middle

variable (h : Middle R a u₀ v w)
include h

omit [Fintype V] in
theorem symm : Middle R a v u₀ w :=
  ⟨h.ne.symm,fun hv => h.apart hv.symm,h.right.symm,h.left.symm,
    fun _ e => (h.only _ e).symm,h.inactive⟩

omit [Fintype V] in
theorem path (root : A.root = v) (graph : A.graph = R.graph) :
    A.parent u₀ = w ∧ A.parent w = v := by
  have f : A.parent v = v := by rw [← root,A.fixed]
  have hw : A.graph.Adj w v := by rw [graph]; exact h.right
  have hu : A.graph.Adj u₀ w := by rw [graph]; exact h.left
  have pw := (A.adj_iff.mp hw).2.resolve_right (fun he => hw.ne (he.symm.trans f))
  exact ⟨(A.adj_iff.mp hu).2.resolve_right (fun he => h.ne (he.symm.trans pw)),pw⟩

theorem side (one : Root.Principle.{u}) (size : Root.Λ*Fintype.card V ≤ D)
    (large : 4*D < P) (arm : Branch R u₀ w) : Restored R a u₀ v D P := by
  obtain ⟨e,z,ue,ew,ez,zu⟩ := arm
  obtain ⟨A,root,graph⟩ := Rooting.exists_graph R.isTree v
  obtain ⟨pu,pw⟩ := h.path root graph
  have ev : e ≠ v := fun eq => h.apart (eq ▸ ue)
  have zw : z ≠ w := by
    rintro rfl
    exact ev ((h.only _ ez.symm).resolve_left ue.ne.symm)
  rw [← graph] at ue ez
  have pe := (A.adj_iff.mp ue).2.resolve_left (fun eq => ew (eq.symm.trans pu))
  have pz := (A.adj_iff.mp ez).2.resolve_left (fun eq => zu (eq.symm.trans pe))
  have zv : z ≠ v := by
    intro h
    rw [h,← root,A.fixed,root] at pz
    exact ev pz.symm
  have b : Bridge A a u₀ v e z w :=
    ⟨root,h.ne,h.left.ne,ue,ez,ev,ew,zu,zv,zw,fun eq => (h.right.ne eq).elim,
      fun _ => ⟨pu,pw,by rw [graph]; exact h.only,h.inactive⟩⟩
  exact b.open_up one size large graph

#print axioms side

end Middle
end Cut.Double
