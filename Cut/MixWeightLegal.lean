import Cut.MixWeightEarlier

/-! Every proposed survivor lies in the correct local range, avoids
the fixed entries and has strictly positive incident lengths.
Internal equalities are tested separately. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

variable {V J C W : Type*} {L : Layout V J C} {path : Bool}

def Windows.Paid (U : Windows L path W) (σ : W → Bool) : Edge V → Prop
  | .mobile x y => U.Live σ x ∧ U.Live σ y
  | .contact x _ => U.Live σ x

namespace Plan
open Windows

variable [Fintype V] [DecidableEq V] [Fintype W] (P : Plan V J C W path)

structure Legal (z : Result V W) : Prop where
  vertex : ∀ x, P.U.Live z.pending x → z.label x ∈ ranks P.d.H ∧ z.label x ∉ P.fixed.labels
  length : ∀ g ∈ P.s, P.U.Paid z.pending g →
    0 < g.read z.label ∧ g.read z.label < P.d.H ∧ g.read z.label ∉ P.fixed.bills
  anchor : ∀ w, z.pending w = true → ∃ u ∈ P.D.ordinary ++ P.D.packet,
    ∀ i, retained i → z.label (P.U.slot w i) = tuple path u i

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem vertex_safe {q : State V W path} (h : q ∈ P.finalState.supp) {x : V}
    (l : P.U.Live (P.pending q) x) :
    q.label x ∈ ranks P.d.H ∧ q.label x ∉ P.fixed.labels := by
  by_cases b : P.frozen q.raw x
  · have t := P.frozen_safe h b l
    exact ⟨t.1,t.2.1⟩
  have t := (P.final_processed h x).2 b l
  exact ⟨t.1,t.2.1⟩

theorem final_legal {q : State V W path} (h : q ∈ P.finalState.supp) :
    P.Legal (P.result q) := by
  refine ⟨fun _ l => P.vertex_safe h l,?_,?_⟩
  · intro g hg live
    cases g with
    | contact x a =>
      have c := mem_contactsAt.mpr hg
      have n : ¬ P.frozen q.raw x := by
        intro b
        rw [(P.frozen_safe h b live).2.2] at c
        exact notMem_empty _ c
      have s := (P.final_processed h x).2 n live
      obtain ⟨lo,free⟩ := s.2.2.1 a c
      have m := (mem_ranks.mp s.1).2
      have z := (P.near c).1
      exact ⟨sub_pos.mpr lo,by change q.label x-a < P.d.H; omega,free⟩
    | mobile x y =>
      obtain ⟨l,m⟩ := live
      have a := mem_ranks.mp (P.vertex_safe h l).1
      have b := mem_ranks.mp (P.vertex_safe h m).1
      have ok : |q.label y-q.label x| ∉ P.forbidden := by
        rcases P.earlier (x := x) (y := y) (Or.inl hg) l m with ⟨n,t⟩|⟨n,t⟩
        · rw [abs_sub_comm]
          exact ((P.final_processed h x).2 n l).2.2.2 y t
        exact ((P.final_processed h y).2 n m).2.2.2 x t
      simp only [forbidden,mem_insert,not_or] at ok
      refine ⟨lt_of_le_of_ne (abs_nonneg _) (Ne.symm ok.1),?_,ok.2⟩
      change |q.label y-q.label x| < P.d.H
      rw [abs_eq_max_neg]
      omega
  intro w t
  obtain ⟨u,hu,_,g⟩ := P.final_anchor h t
  exact ⟨u,hu,g⟩

theorem repaired_legal {z : Result V W} (h : z ∈ P.repaired.supp) : P.Legal z := by
  obtain ⟨q,hq,rfl⟩ := (Pick.Law.mem_map _).mp h
  exact P.final_legal hq

#print axioms repaired_legal
end Plan

end Cut.MixWeight
