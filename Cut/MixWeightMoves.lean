import Cut.MixWeightBadCost

/-! A changed label or a restored leaf uses one fresh draw. An
unchanged vertex retains both its pending status and raw value. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def labelEvent (x : V) (j : ℤ) (z : Result V W) :=
  ¬ P.U.Held z.pending x ∧ z.label x = j

def vertexEvent (x : V) (j : ℤ) (z : Result V W) :=
  P.U.Live z.pending x ∧ z.label x = j

def edgeEvent (g : Edge V) (j : ℤ) (z : Result V W) :=
  P.U.Paid z.pending g ∧ g.read z.label = j

def pendingEvent (w : W) (j : ℤ) (z : Result V W) :=
  z.pending w = true ∧ z.label (P.first w) = j

def increase := P.cost * (2*P.repairCost)

theorem increase_nonneg : 0 ≤ P.increase :=
  mul_nonneg P.cost_nonneg (mul_nonneg (by norm_num) (P.budget_nonneg _))

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem unchanged {q : State V W path} (h : q ∈ P.finalState.supp) {x : V}
    (m : x ∉ q.changed) :
    q.label x = P.rawAt q x ∧
    (P.U.Held (P.pending q) x ↔ P.U.Held (mode q.raw) x) ∧
    (P.U.Live (P.pending q) x ↔ P.served q x) := by
  have l : P.U.Live (P.pending q) x ↔ P.served q x := by
    refine ⟨?_,fun a => P.still_live a⟩
    intro b
    by_contra v
    have r : P.Restore q x := ⟨v,b⟩
    have n : path = false := by
      obtain ⟨_,_,_,_,c,_,_⟩ := P.restore_iff.mp r
      exact c
    exact m ((P.final_processed h x).1.mpr ⟨by simp [frozen,n],Or.inl r⟩)
  refine ⟨(P.walk_support (l := P.orderList) h).2.2 x m,?_,l⟩
  constructor
  · rintro ⟨w,i,e,a⟩
    exact ⟨w,i,e,P.pending_raw a⟩
  intro b
  by_contra n
  have t := l.mp (P.U.not_held_live n)
  obtain ⟨w,i,rfl,c⟩ := b
  rcases t w i rfl c with r|⟨p,_⟩
  · have e : i = Reserve.first path := Fin.ext r
    rw [e] at m
    exact n ⟨w,i,rfl,by simp [pending,c,show P.first w ∉ q.changed from m]⟩
  exact n ⟨w,i,rfl,P.frozen_pending p c⟩

theorem fresh_point (x : V) (j : ℤ) :
    prob P.finalState (fun q => x ∈ q.changed ∧ q.label x = j) ≤ P.increase := by
  have h := P.fresh_set x (fun _ => {j}) (fun _ _ _ _ => rfl) (n := 1) (by simp)
  simp only [mem_singleton,Nat.cast_one,one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (P.vertex_change x) P.cost_nonneg)

theorem vertex_point (x : V) (j : ℤ) :
    prob P.repaired (P.vertexEvent x j) ≤
      (1+8*P.d.p.labelRate (P.L.role x))/P.d.H + P.increase := by
  rw [repaired,Event.map]
  have t := (P.raw_prob (P.oldLabel x j)).trans_le
    ((P.raw_label_le x j).trans (P.L.label_individual P.d x j))
  apply le_trans _ (add_le_add t (P.fresh_point x j))
  apply Event.cover
  intro q h m
  by_cases b : x ∈ q.changed
  · exact Or.inr ⟨b,m.2⟩
  have a := P.unchanged h b
  exact Or.inl ⟨a.2.2.mp m.1,a.1.symm.trans m.2⟩

theorem label_pointwise (x : V) (j : ℤ) :
    prob P.repaired (P.labelEvent x j) ≤
      (P.U.proposals P.K).avg (P.U.ordinaryVertex (hit j) x) + P.increase := by
  rw [repaired,Event.map]
  let F (z : Proposal V W path) := ¬ P.U.Held (mode z) x ∧ P.U.value P.d.H z x = j
  have t : prob P.finalState (fun q => F q.raw) =
      (P.U.proposals P.K).avg (P.U.ordinaryVertex (hit j) x) :=
    (P.raw_prob F).trans (Pick.Law.avg_congr _ fun z _ => (P.ordinary_vertex x j z).symm)
  apply le_trans _ (add_le_add t.le (P.fresh_point x j))
  apply Event.cover
  intro q h m
  by_cases b : x ∈ q.changed
  · exact Or.inr ⟨b,m.2⟩
  have a := P.unchanged h b
  exact Or.inl ⟨fun u => m.1 (a.2.1.mpr u),a.1.symm.trans m.2⟩

#print axioms vertex_point
#print axioms label_pointwise
end Plan

end Cut.MixWeight
