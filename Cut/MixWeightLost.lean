import Cut.MixWeightMoves

/-! Charges for the loss of a large length. When both raw endpoint
labels are in range, each lies in an end strip of the required
width. One overflow charge suffices otherwise. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

def High (H r x : ℤ) := H-r ≤ x ∧ x < H
def EndStrip (H r x : ℤ) := x < r ∨ H-r ≤ x

theorem end_strip {H r x y : ℤ} (hy : y ∈ ranks H) (h : High H r |y-x|) :
    EndStrip H r x := by
  simp only [mem_ranks,High,EndStrip,abs_eq_max_neg] at hy h ⊢
  omega

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def strip (r : ℤ) := P.fixed.labels.filter (EndStrip P.d.H r)

def lost (r : ℤ) (x : V) (q : State V W path) :=
  (P.served q x ∧ P.rawAt q x ∈ P.fringe) ∨
    (P.served q x ∧ x ∈ q.changed ∧ EndStrip P.d.H r (P.rawAt q x))

def lossCost (r : ℤ) :=
  (3*(P.d.R : ℝ)+1)*(2/(P.d.H : ℝ)) + P.budget (P.strip r).card

def oldHigh (r : ℤ) (g : Edge V) (q : State V W path) :=
  P.U.Paid (mode q.raw) g ∧ High P.d.H r (g.read (P.rawAt q))

def newHigh (r : ℤ) (g : Edge V) (z : Result V W) :=
  P.U.Paid z.pending g ∧ High P.d.H r (g.read z.label)

theorem loss_nonneg (r : ℤ) : 0 ≤ P.lossCost r := by
  have := P.d.h
  have := P.d.r
  exact add_nonneg (by positivity) (P.budget_nonneg _)

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem lost_le (r : ℤ) (x : V) : prob P.finalState (P.lost r x) ≤ P.lossCost r := by
  have b := P.d.h
  have u := (P.raw_labels x P.fringe).trans
    (mul_le_mul_of_nonneg_right P.fringe_size (by positivity))
  have v := P.charge x (EndStrip P.d.H r) (P.strip r)
    (fun _ hx h => mem_filter.mpr ⟨hx,h⟩)
  exact (Event.union _ _ _).trans (add_le_add u v)

theorem left_unchanged {q : State V W path} (h : q ∈ P.finalState.supp)
    {r : ℤ} {x y : V} (a : P.served q x) (b : P.served q y)
    (l : ¬ P.lost r x q) (m : ¬ P.lost r y q)
    (k : High P.d.H r |P.rawAt q y-P.rawAt q x|) :
    q.label x = P.rawAt q x := by
  have t := (P.walk_support (l := P.orderList) h).1
  have v := P.raw_range t b
  have range := (P.interior v (fun z => m (Or.inl ⟨b,z⟩))).1
  exact (P.unchanged h (fun u => l (Or.inr ⟨a,u,end_strip range k⟩))).1

theorem high_cost (r : ℤ) {g : Edge V} (h : g ∈ P.s) :
    prob P.finalState (P.oldHigh r g) ≤ prob P.repaired (P.newHigh r g) + 2*P.lossCost r := by
  rw [repaired,Event.map,two_mul]
  cases g with
  | mobile x y =>
    apply le_trans _ (add_le_add le_rfl ((Event.union _ (P.lost r x) (P.lost r y)).trans
      (add_le_add (P.lost_le r x) (P.lost_le r y))))
    apply Event.cover
    intro q hq t
    by_cases v : P.lost r x q ∨ P.lost r y q
    · exact Or.inr v
    obtain ⟨a,b⟩ := not_or.mp v
    have u : High P.d.H r |P.rawAt q y-P.rawAt q x| := t.2
    have f := P.left_unchanged hq t.1.1 t.1.2 a b u
    rw [abs_sub_comm] at u
    have e := P.left_unchanged hq t.1.2 t.1.1 b a u
    left
    refine ⟨⟨P.still_live t.1.1,P.still_live t.1.2⟩,?_⟩
    change High P.d.H r |q.label y-q.label x|
    rw [f,e,abs_sub_comm]
    exact u
  | contact x a =>
    apply le_trans _ (add_le_add le_rfl (le_add_of_le_of_nonneg
      (P.lost_le r x) (P.loss_nonneg r)))
    apply Event.cover
    intro q hq t
    by_cases b : x ∈ q.changed
    · have u := (P.near (mem_contactsAt.mpr h)).1
      have v : High P.d.H r (P.rawAt q x-a) := t.2
      exact Or.inr (Or.inr ⟨t.1,b,Or.inr (by unfold High at v; omega)⟩)
    left
    refine ⟨P.still_live t.1,?_⟩
    change High P.d.H r (q.label x-a)
    rw [(P.unchanged hq b).1]
    exact t.2

#print axioms high_cost
end Plan

end Cut.MixWeight
