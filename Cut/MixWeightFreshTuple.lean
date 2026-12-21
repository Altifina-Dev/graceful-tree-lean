import Cut.MixWeightBadEntry

/-! Conditional joint estimates for fresh choices. Remove the
latest prescribed coordinate, keeping the event on the earlier
ones and an arbitrary restriction on the raw proposal. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)
variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def New (s : Finset V) (f : V → ℤ) (F : Proposal V W path → Prop) (q : State V W path) :=
  F q.raw ∧ ∀ x ∈ s, x ∈ q.changed ∧ q.label x = f x

theorem fresh_tuple (s : Finset V) (f : V → ℤ) (F : Proposal V W path → Prop) :
    prob P.finalState (New s f F) ≤ P.cost^s.card * prob (P.U.proposals P.K) F := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      unfold New
      simpa using (P.raw_prob F).le
    obtain ⟨x,hx,maximal⟩ := s.exists_max_image P.rank h
    let t := s.erase x
    have known : P.Known x (New t f F) := by
      intro q y le a
      unfold New
      apply propext
      apply and_congr_right
      intro _
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      have m := mem_erase.mp hi
      have n : i ≠ y := by
        intro e
        subst y
        exact m.1 (P.order.inj (le_antisymm (maximal i m.2) le))
      simp only [State.replace,mem_insert,n,false_or,Function.update_of_ne n]
    let z : State V W path → Finset ℤ := fun _ => {f x}
    have a := P.expose known (s := z) (fun _ _ _ _ => rfl) (k := 1)
      (fun _ => (card_singleton _).le)
    rw [Nat.cast_one,one_mul] at a
    have d : prob P.finalState (New s f F) ≤
        prob P.finalState (Target x (New t f F) z) := by
      apply Event.mono
      intro q _ m
      exact ⟨⟨(m.2 _ hx).1,m.1,fun i hi => m.2 i (mem_erase.mp hi).2⟩,
        mem_singleton.mpr (m.2 _ hx).2⟩
    have e : prob P.finalState (Matches x (New t f F)) ≤ prob P.finalState (New t f F) :=
      Event.mono _ (fun _ _ m => m.2)
    have c := e.trans (ih t (erase_ssubset hx))
    apply (d.trans a).trans
    apply (mul_le_mul_of_nonneg_left c P.cost_nonneg).trans_eq
    have sz : s.card = t.card+1 := (card_erase_add_one hx).symm
    rw [sz,pow_succ',mul_assoc]

#print axioms fresh_tuple
end Plan

end Cut.MixWeight
