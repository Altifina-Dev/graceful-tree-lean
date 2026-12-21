import Cut.MixWeightMoves

/-! Any increase in the weight at a specified length can be
charged to a last fresh endpoint. A cut at the first endpoint
can use the raw value of the second, even if the second changes
on other outcomes. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)
variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem fresh_distance (x : V) (f : State V W path → ℤ) (k : P.Known x f) (j : ℤ) :
    prob P.finalState (fun q => x ∈ q.changed ∧ |q.label x - f q| = j) ≤ 2*P.increase := by
  let s (q : State V W path) := across {j} (f q)
  have size (q) : (s q).card ≤ 2 := by
    simpa only [card_singleton,mul_one] using across_card {j} (f q)
  have known : P.Known x s := by
    intro q y le a
    unfold s
    rw [k _ _ le]
  have h := (P.fresh_set x s known size).trans
    (mul_le_mul_of_nonneg_left (P.vertex_change x) (mul_nonneg (by positivity) P.cost_nonneg))
  rw [Nat.cast_ofNat,mul_assoc] at h
  apply le_trans _ h
  apply Event.mono
  intro q _ m
  exact ⟨m.1,across_mem (mem_singleton.mpr m.2)⟩

theorem changed_pair {x y : V} (n : x ≠ y) (j : ℤ) :
    prob P.finalState (fun q => (x ∈ q.changed ∨ y ∈ q.changed) ∧
      |q.label y-q.label x| = j) ≤ 4*P.increase := by
  have step (x y : V) (b : P.rank x < P.rank y) :
      prob P.finalState (fun q => (x ∈ q.changed ∨ y ∈ q.changed) ∧
        |q.label y-q.label x| = j) ≤ 4*P.increase := by
    have earlier : P.Known y (fun q => q.label x) := by
      intro q z t a
      have ne : x ≠ z := fun e => (ne_of_lt (b.trans_le t)) (congrArg P.rank e)
      exact Function.update_of_ne ne _ _
    have a := P.fresh_distance y _ earlier j
    have c := P.fresh_distance x (fun q => P.rawAt q y) (fun _ _ _ _ => rfl) j
    apply le_trans _ ((add_le_add a c).trans_eq (by ring))
    apply Event.cover
    intro q h m
    by_cases v : y ∈ q.changed
    · exact Or.inl ⟨v,m.2⟩
    right
    refine ⟨m.1.resolve_right v,?_⟩
    rw [← (P.unchanged h v).1,abs_sub_comm]
    exact m.2
  rcases Nat.lt_or_gt_of_ne (show P.rank x ≠ P.rank y from fun e => n (P.order.inj e)) with b|b
  · exact step x y b
  simpa only [or_comm,abs_sub_comm] using step y x b

theorem edge_pointwise {g : Edge V} (h : g ∈ P.s) (j : ℤ) :
    prob P.repaired (P.edgeEvent g j) ≤
      (P.U.proposals P.K).avg (P.U.ordinaryEdge P.d.H (hit j) g) + 4*P.increase := by
  rw [repaired,Event.map]
  have t : prob P.finalState (fun q => P.oldEdge g j q.raw) =
      (P.U.proposals P.K).avg (P.U.ordinaryEdge P.d.H (hit j) g) :=
    (P.raw_prob _).trans (Pick.Law.avg_congr _ fun z _ => (P.ordinary_edge h j z).symm)
  rw [← t]
  cases g with
  | contact x a =>
    have u : P.increase ≤ 4*P.increase := by linarith [P.increase_nonneg]
    apply le_trans _ (add_le_add le_rfl ((P.fresh_point x (j+a)).trans u))
    apply Event.cover
    intro q hq m
    have e : q.label x-a = j := m.2
    by_cases b : x ∈ q.changed
    · exact Or.inr ⟨b,by omega⟩
    have k := P.unchanged hq b
    left
    exact ⟨k.2.2.mp m.1,by change P.rawAt q x-a = j; rwa [← k.1]⟩
  | mobile x y =>
    apply le_trans _ (add_le_add le_rfl (P.changed_pair (P.regular.valid _ h).1 j))
    apply Event.cover
    intro q hq m
    by_cases b : x ∈ q.changed ∨ y ∈ q.changed
    · exact Or.inr ⟨b,m.2⟩
    obtain ⟨a,c⟩ := not_or.mp b
    have u := P.unchanged hq a
    have v := P.unchanged hq c
    left
    refine ⟨⟨u.2.2.mp m.1.1,v.2.2.mp m.1.2⟩,?_⟩
    change |P.rawAt q y-P.rawAt q x| = j
    rw [← u.1,← v.1]
    exact m.2

#print axioms edge_pointwise
end Plan

end Cut.MixWeight
