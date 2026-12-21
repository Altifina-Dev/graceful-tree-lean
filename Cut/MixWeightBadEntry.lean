import Cut.MixWeightRawLabels

/-! Charges for exceptional raw entries. The broad boundary strip
also pays for every nonpositive signed contact. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def rawAt (q : State V W path) := P.U.value P.d.H q.raw
def served (q : State V W path) := P.U.Live (mode q.raw)

def fringe := Ico (-P.d.R) (P.d.R+1) ∪ Ico P.d.H (P.d.H+P.d.R)

theorem fringe_size : (P.fringe.card : ℝ) ≤ 3*P.d.R + 1 := by
  have t := P.d.r
  have a : (P.fringe.card : ℤ) ≤ 3*P.d.R+1 := by
    have m := card_union_le (Ico (-P.d.R) (P.d.R+1)) (Ico P.d.H (P.d.H+P.d.R))
    rw [Int.card_Ico,Int.card_Ico] at m
    unfold fringe
    omega
  exact_mod_cast a

theorem interior {x : ℤ} (h : x ∈ P.d.range) (n : x ∉ P.fringe) :
    x ∈ ranks P.d.H ∧ P.d.R < x := by
  have t := P.d.r
  simp only [fringe,Draw.range,mem_union,mem_Ico,mem_ranks] at h n ⊢
  omega

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem raw_prob (F : Proposal V W path → Prop) :
    prob P.finalState (fun q => F q.raw) = prob (P.U.proposals P.K) F :=
  P.raw_test _ (fun z => MixMenu.hit (F z))

theorem raw_labels (x : V) (s : Finset ℤ) :
    prob P.finalState (fun q => P.served q x ∧ P.rawAt q x ∈ s) ≤
      s.card * (2/(P.d.H : ℝ)) := by
  apply Event.many _ s (fun j q => P.oldLabel x j q.raw)
  · exact fun _ _ h => ⟨_,h.2,h.1,rfl⟩
  exact fun _ _ => (P.raw_prob _).trans_le (P.label_point x _)

theorem raw_edge {g : Edge V} (h : g ∈ P.s) (s : Finset ℤ) :
    prob P.finalState (fun q => P.U.Paid (mode q.raw) g ∧ g.read (P.rawAt q) ∈ s) ≤
      s.card * (10/(P.d.H : ℝ)) := by
  apply Event.many _ s (fun j q => P.oldEdge g j q.raw)
  · exact fun _ _ m => ⟨_,m.2,m.1,rfl⟩
  exact fun _ _ => (P.raw_prob _).trans_le (P.edge_point h _)

theorem raw_adjacent {x y : V} (a : nextTo P.s x y) (s : Finset ℤ) :
    prob P.finalState (fun q => (P.served q x ∧ P.served q y) ∧
      |P.rawAt q x-P.rawAt q y| ∈ s) ≤ s.card * (10/(P.d.H : ℝ)) := by
  rcases a with h|h
  · have eq (q : State V W path) :
        |P.rawAt q x-P.rawAt q y| = (Edge.mobile x y).read (P.rawAt q) := abs_sub_comm _ _
    simp only [eq]
    exact P.raw_edge h s
  simpa only [Paid,and_comm,served,Edge.read] using P.raw_edge h s

theorem fresh_set (x : V) (f : State V W path → Finset ℤ)
    (k : P.Known x f) {n : ℕ} (size : ∀ q, (f q).card ≤ n) :
    prob P.finalState (fun q => x ∈ q.changed ∧ q.label x ∈ f q) ≤
      n*P.cost * prob P.finalState (fun q => x ∈ q.changed) := by
  have h := P.expose (F := fun _ => True) (fun _ _ _ _ => rfl) k size
  unfold Target Matches at h
  simpa only [and_true] using h

theorem fresh_bound (x : V) (f : State V W path → Finset ℤ)
    (k : P.Known x f) {n : ℕ} (size : ∀ q, (f q).card ≤ n) :
    prob P.finalState (fun q => x ∈ q.changed ∧ q.label x ∈ f q) ≤ n*P.cost :=
  (P.fresh_set x f k size).trans (mul_le_of_le_one_right
    (mul_nonneg (by positivity) P.cost_nonneg) (MixMenu.prob_bounds _ _).2)

#print axioms raw_adjacent
#print axioms fresh_bound
end Plan

end Cut.MixWeight
