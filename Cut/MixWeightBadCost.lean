import Cut.MixWeightBadEdge

/-! A changed raw label is charged to a fixed-label hit or to a
uniform error budget. The set of chargeable fixed labels can be
restricted, in particular to just one or two end strips. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def budget (k : ℕ) :=
  (3*(P.d.R : ℝ)+1+k) * (2/(P.d.H : ℝ)) +
  (P.fixed.bills.card * (10/(P.d.H : ℝ)) + 2*P.priorBill)

def repairCost := P.budget P.fixed.labels.card

theorem budget_nonneg (k : ℕ) : 0 ≤ P.budget k := by
  have := P.d.h
  have := P.d.r
  have := P.cost_nonneg
  unfold budget priorBill
  positivity

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem repair_failure {q : State V W path} (h : q ∈ P.finalState.supp) {x : V}
    (m : P.served q x) (t : x ∈ q.changed) :
    P.rawAt q x ∈ P.fringe ∨ P.rawAt q x ∈ P.fixed.labels ∨
      P.contactFailure x q ∨ ∃ y ∈ P.cap x, P.priorFailure x y q := by
  have change := (P.final_processed h x).1.mp t
  have bad : ¬ P.Safe q x (P.rawAt q x) :=
    ((change.2.resolve_left (fun b => b.1 m)).2)
  have st := (P.walk_support (l := P.orderList) h).1
  by_contra v
  simp only [not_or] at v
  obtain ⟨f,n,c,e⟩ := v
  obtain ⟨range,lo⟩ := P.interior (P.raw_range st m) f
  apply bad
  refine ⟨range,n,?_,?_⟩
  · intro a ha
    exact ⟨lt_of_le_of_lt (P.near ha).2 lo,fun b => c ⟨a,ha,m,b⟩⟩
  intro y hy k
  exact e ⟨y,(mem_filter.mp hy).1,⟨m,(mem_filter.mp hy).2.1⟩,k⟩

theorem charge (x : V) (T : ℤ → Prop) (s : Finset ℤ)
    (incl : ∀ i ∈ P.fixed.labels, T i → i ∈ s) :
    prob P.finalState (fun q => P.served q x ∧ x ∈ q.changed ∧ T (P.rawAt q x)) ≤
      P.budget s.card := by
  have t := P.raw_labels x (P.fringe ∪ s)
  have f : ((P.fringe ∪ s).card : ℝ) ≤ 3*(P.d.R : ℝ)+1+s.card := by
    have u : ((P.fringe ∪ s).card : ℝ) ≤ (P.fringe.card : ℝ)+s.card := by
      exact_mod_cast card_union_le P.fringe s
    exact u.trans (add_le_add P.fringe_size le_rfl)
  have a := P.d.h
  have b := t.trans (mul_le_mul_of_nonneg_right f (by positivity))
  apply le_trans _ (add_le_add b ((Event.union _ (P.contactFailure x)
    (fun q => ∃ y ∈ P.cap x, P.priorFailure x y q)).trans
      (add_le_add (P.contacts x) (P.priors x))))
  apply Event.cover
  intro q h m
  rcases P.repair_failure h m.1 m.2.1 with g|g|g
  · exact Or.inl ⟨m.1,mem_union_left _ g⟩
  · exact Or.inl ⟨m.1,mem_union_right _ (incl _ g m.2.2)⟩
  exact Or.inr g

theorem served_change (x : V) :
    prob P.finalState (fun q => P.served q x ∧ x ∈ q.changed) ≤ P.repairCost := by
  simpa only [and_true,repairCost] using
    P.charge x (fun _ => True) P.fixed.labels (fun _ h _ => h)

theorem vertex_change (x : V) :
    prob P.finalState (fun q => x ∈ q.changed) ≤ 2*P.repairCost := by
  rw [two_mul]
  by_cases b : P.U.Inside x
  · obtain ⟨w,i,rfl⟩ := b
    apply le_trans _ (add_le_add (P.served_change (P.U.slot w i)) (P.served_change (P.first w)))
    apply Event.cover
    intro q h m
    rcases ((P.final_processed h _).1.mp m).2 with r|⟨a,_⟩
    · obtain ⟨u,j,e,_,_,_,t⟩ := P.restore_iff.mp r
      rw [(P.U.inj e).1] at t
      right
      exact ⟨(P.U.live_slot _ _ _).mpr (fun _ => Or.inl rfl),t⟩
    exact Or.inl ⟨a,m⟩
  apply le_trans _ (le_add_of_le_of_nonneg (P.served_change x) (P.budget_nonneg _))
  apply Event.mono
  intro q _ m
  exact ⟨fun w i e _ => (b ⟨w,i,e⟩).elim,m⟩

#print axioms charge
#print axioms vertex_change
end Plan

end Cut.MixWeight
