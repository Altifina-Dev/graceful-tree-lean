import Cut.MixWeightBadEntry

/-! A bad length to a predecessor is charged either to the old
edge itself or to the fresh choice at that predecessor. The
resulting bound has no factor depending on component order. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def priorFailure (x y : V) (q : State V W path) :=
  (P.served q x ∧ P.served q y) ∧ |P.rawAt q x-q.label y| ∈ P.forbidden

def contactFailure (x : V) (q : State V W path) :=
  ∃ c ∈ contactsAt P.s x, P.served q x ∧ P.rawAt q x-c ∈ P.fixed.bills

def priorBill := P.forbidden.card * (10/(P.d.H : ℝ)) +
  (2*P.forbidden.card : ℕ)*P.cost

theorem cap_adj {x y : V} (h : y ∈ P.cap x) : nextTo P.s x y := by
  have t : y ∈ verticesAt P.s x := by
    unfold cap at h
    split at h
    · exact h
    exact (mem_filter.mp h).1
  exact (mem_filter.mp t).2

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem prior_cost {x y : V} (a : nextTo P.s x y) :
    prob P.finalState (P.priorFailure x y) ≤ P.priorBill := by
  have fresh := P.fresh_bound y (fun q => across P.forbidden (P.rawAt q x))
    (fun _ _ _ _ => rfl) (fun _ => across_card _ _)
  apply le_trans _ (add_le_add (P.raw_adjacent a P.forbidden) fresh)
  apply Event.cover
  intro q h m
  by_cases b : y ∈ q.changed
  · right
    refine ⟨b,across_mem ?_⟩
    rw [abs_sub_comm]
    exact m.2
  left
  have u := (P.walk_support (l := P.orderList) h).2.2 y b
  exact ⟨m.1,by simpa only [u,rawAt] using m.2⟩

theorem priors (x : V) :
    prob P.finalState (fun q => ∃ y ∈ P.cap x, P.priorFailure x y q) ≤ 2*P.priorBill := by
  apply (Event.many _ (P.cap x) (P.priorFailure x) (fun _ _ h => h)
    (fun _ h => P.prior_cost (P.cap_adj h))).trans
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast P.cap_size x)
  have := P.d.h
  have := P.cost_nonneg
  unfold priorBill
  positivity

theorem contacts (x : V) :
    prob P.finalState (P.contactFailure x) ≤ P.fixed.bills.card * (10/(P.d.H : ℝ)) := by
  have h (c : ℤ) (hc : c ∈ contactsAt P.s x) :
      prob P.finalState (fun q => P.served q x ∧ P.rawAt q x-c ∈ P.fixed.bills) ≤
        P.fixed.bills.card * (10/(P.d.H : ℝ)) :=
    P.raw_edge (mem_contactsAt.mp hc) P.fixed.bills
  apply (Event.many _ (contactsAt P.s x)
    (fun c q => P.served q x ∧ P.rawAt q x-c ∈ P.fixed.bills)
    (fun _ _ a => a) h).trans
  have := P.d.h
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast P.order.contact x)

#print axioms priors
#print axioms contacts
end Plan

end Cut.MixWeight
