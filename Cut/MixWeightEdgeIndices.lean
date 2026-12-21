import Cut.MixWeightRepresent

/-! No surviving mobile edge identifies its two endpoints and no
two such edges share the same unordered pair of representatives.
The latter uses the separation of the two outside neighbors of a
pending path. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

variable {V J C W : Type*} {L : Layout V J C} {path : Bool}

namespace Windows
variable (U : Windows L path W)

theorem index_repr (σ : W → Bool) (x : V) :
    U.index σ (U.repr σ x) = U.index σ x := by
  by_cases a : U.Inside x
  · obtain ⟨w,i,rfl⟩ := a
    cases b : σ w <;> simp [U.repr_slot,index,U.owner_slot,b]
  rw [U.repr_out σ a]

theorem same_repr {x y : V} {σ : W → Bool} (a : U.Live σ x) (b : U.Live σ y)
    (n : x ≠ y) (e : U.repr σ x = U.repr σ y) :
    path = true ∧ ∃ w i j, U.slot w i = x ∧ U.slot w j = y ∧
      σ w = true ∧ retained i ∧ retained j := by
  have t : U.index σ x = U.index σ y := by
    rw [← U.index_repr σ x,e,U.index_repr]
  obtain ⟨w,i,j,rfl,rfl,h⟩ := U.equal_index n t
  have p := a w i rfl h
  have q := b w j rfl h
  refine ⟨?_,w,i,j,rfl,rfl,h,p,q⟩
  by_contra v
  have c := p.resolve_right (fun k => v k.1)
  have d := q.resolve_right (fun k => v k.1)
  exact n (congrArg (U.slot w) (Fin.ext (c.trans d.symm)))

theorem outside_unique {x y : V} (out : ¬ U.Inside x)
    {σ : W → Bool} (e : U.repr σ x = U.repr σ y) : x = y := by
  by_contra n
  have t : U.index σ x = U.index σ y := by
    rw [← U.index_repr σ x,e,U.index_repr]
  obtain ⟨w,i,_,g,_,_⟩ := U.equal_index n t
  exact out ⟨w,i,g⟩

end Windows

namespace Plan
open Windows

variable [Fintype V] [DecidableEq V] [Fintype W] (P : Plan V J C W path)
variable {x y u v : V} {σ : W → Bool}

theorem neighbor_outside (edge : nextTo P.s x y) (a : P.U.Live σ x) (b : P.U.Live σ y)
    (held : P.U.Held σ x) : ¬ P.U.Inside y := by
  obtain ⟨w,i,rfl,h⟩ := held
  rcases P.neighbor_link edge with ⟨j,l,rfl⟩|⟨_,out⟩
  · have t := a w i rfl h
    have r := b w j rfl h
    rcases l with l|l
    · exact (retained_next (⟨(i,j),l.symm⟩ : Step path) t r).elim
    exact (retained_next (⟨(j,i),l.symm⟩ : Step path) r t).elim
  exact out

theorem distinct_repr (edge : nextTo P.s x y) (a : P.U.Live σ x) (b : P.U.Live σ y) :
    P.U.repr σ x ≠ P.U.repr σ y := by
  have n : x ≠ y := by
    rcases edge with h|h
    · exact (P.regular.valid _ h).1
    exact Ne.symm (P.regular.valid _ h).1
  intro e
  obtain ⟨_,w,i,j,h,k,t,_⟩ := P.U.same_repr a b n e
  exact P.neighbor_outside edge a b ⟨w,i,h,t⟩ ⟨w,j,k⟩

theorem edge_coords (e : nextTo P.s x y) (f : nextTo P.s u v)
    (a : P.U.Live σ x) (b : P.U.Live σ y) (c : P.U.Live σ u)
    (p : P.U.repr σ x = P.U.repr σ u) (q : P.U.repr σ y = P.U.repr σ v) :
    x = u := by
  by_contra n
  obtain ⟨k,w,i,j,rfl,rfl,g,_⟩ := P.U.same_repr a c n p
  have out := P.neighbor_outside e a b ⟨w,i,rfl,g⟩
  have h := P.U.outside_unique out q
  subst v
  exact n (congrArg (P.U.slot w) (P.order.separate k w i j y out e f))

#print axioms edge_coords
end Plan

end Cut.MixWeight
