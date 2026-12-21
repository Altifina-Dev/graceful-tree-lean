import Cut.MixWeightFrozen

/-! Each surviving mobile edge has an endpoint responsible for
checking it. A restored leaf is later than its parent. Two frozen
path ends cannot be adjacent. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

theorem neighbor_link {w : W} {i : Pos path} {y : V}
    (a : nextTo P.s (P.U.slot w i) y) : P.U.Linked w i y := by
  rcases a with h|h
  · exact (P.shape.respect _ h).1 w i rfl
  exact (P.shape.respect _ h).2 w i rfl

theorem restored_leaf {q : State V W path} {x y : V}
    (a : nextTo P.s x y) (r : P.Restore q x) : P.rank y < P.rank x := by
  obtain ⟨w,i,rfl,b,c,_,_⟩ := (P.restore_iff).mp r
  rcases P.neighbor_link a with ⟨j,h,rfl⟩|⟨t,_⟩
  · have e : j = Reserve.first path := by
      have l := j.isLt
      have t : arity path = 2 := if_neg (by simp [c])
      apply Fin.ext
      change j.val = 0
      omega
    rw [e]
    exact P.order.parent c w i b
  simp [retained,b,c] at t

theorem one_frozen {q : State V W path} {x y : V}
    (a : nextTo P.s x y) (l : P.U.Live (P.pending q) x) (m : P.U.Live (P.pending q) y)
    (b : P.frozen q.raw x) : ¬ P.frozen q.raw y := by
  obtain ⟨p,w,i,rfl,h⟩ := b
  rintro ⟨_,u,j,rfl,g⟩
  have t := (P.U.live_slot _ w i).mp l (P.frozen_pending p h)
  have r := (P.U.live_slot _ u j).mp m (P.frozen_pending p g)
  rcases P.neighbor_link a with ⟨k,d,e⟩|⟨_,out⟩
  · have eq := (P.U.inj e).2
    have b : arity path = 4 := if_pos p
    rw [eq] at d
    unfold retained at t r
    omega
  exact out ⟨u,j,rfl⟩

theorem earlier {q : State V W path} {x y : V} (a : nextTo P.s x y)
    (l : P.U.Live (P.pending q) x) (m : P.U.Live (P.pending q) y) :
    (¬ P.frozen q.raw x ∧ y ∈ P.prev q.raw x) ∨
    (¬ P.frozen q.raw y ∧ x ∈ P.prev q.raw y) := by
  have n : x ≠ y := by
    rcases a with h|h
    · exact (P.regular.valid _ h).1
    exact Ne.symm (P.regular.valid _ h).1
  have k : P.rank x ≠ P.rank y := fun e => n (P.order.inj e)
  have pick (x y : V) (a : nextTo P.s x y) (m : P.U.Live (P.pending q) y)
      (b : P.rank y < P.rank x ∨ P.frozen q.raw y) : y ∈ P.prev q.raw x := by
    have c : y ∈ P.cap x := by
      have z : y ∈ verticesAt P.s x := mem_filter.mpr ⟨mem_univ _,a⟩
      unfold cap
      split
      · exact z
      next h => exact mem_filter.mpr ⟨z,b.resolve_right (fun k => h k.1)⟩
    refine mem_filter.mpr ⟨c,?_,b⟩
    by_contra v
    have g := P.restored_leaf (nextTo_swap a) (show P.Restore q y from ⟨v,m⟩)
    have t := (P.restore_iff (q := q) (x := y)).mp ⟨v,m⟩
    obtain ⟨_,_,_,_,u,_,_⟩ := t
    exact (not_lt.mpr g.le) (b.resolve_right (fun r => by simp [frozen,u] at r))
  by_cases hx : P.frozen q.raw x
  · exact Or.inr ⟨P.one_frozen a l m hx,pick _ _ (nextTo_swap a) l (Or.inr hx)⟩
  by_cases hy : P.frozen q.raw y
  · exact Or.inl ⟨hx,pick _ _ a m (Or.inr hy)⟩
  rcases Nat.lt_or_gt_of_ne k with b|b
  · exact Or.inr ⟨hy,pick _ _ (nextTo_swap a) l (Or.inl b)⟩
  exact Or.inl ⟨hx,pick _ _ a m (Or.inl b)⟩

#print axioms earlier
end Plan

end Cut.MixWeight
