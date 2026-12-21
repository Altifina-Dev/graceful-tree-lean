import Cut.Distinct
import Mathlib.Data.Finset.Card

/-!
The potential columns for both types of window. The triangle reads
Z, X−Z, −X. Its last column is reversed so that both types use
the existing rotation and packet formulas unchanged.

A scalar choice can simultaneously avoid a bounded list in each
column. This uses exactly the signed tests already needed for rotation.
-/

namespace Cut.MixRepair
open Rotation Rotation.Fresh Rotation.Point List

def edges (path : Bool) := if path then six else three
abbrev Port := Edge × ℤ

theorem oriented (path : Bool) : Oriented (edges path) := by
  intro u v
  cases path <;> cases u <;> cases v <;> decide

theorem edges_nodup (path : Bool) : (edges path).Nodup := by cases path <;> decide

theorem edges_le (path : Bool) : (edges path).length ≤ 6 := by cases path <;> decide

theorem edges_deg (path : Bool) : Degree (edges path) := by
  cases path
  · exact degree_three
  · exact degree_six

theorem different {path : Bool} {e : Edge} (he : e ∈ edges path) : e.1 ≠ e.2 :=
  no_self (oriented _) he

theorem rich_weaken {s n : ℕ} {path : Bool} {K : ℤ} {ok : Admissible}
    (h : Rich n K (edges path) ok) (le : s ≤ n) : Rich s K (edges path) ok := by
  intro C hc good
  obtain ⟨T,ht,t⟩ := h C hc good
  exact ⟨T,by omega,t⟩

private theorem avoid_bound (T : Finset ℤ) (used : Orders) (b : Test)
    (sign : b.2.2 = 1 ∨ b.2.2 = -1) :
    (T.filter (fun t => b.2.1+b.2.2*t ∈ used b.1)).card ≤ (used b.1).length := by
  refine le_trans (Finset.card_le_card_of_injOn (fun t => b.2.1+b.2.2*t)
    (t := (used b.1).toFinset) ?_ ?_) (toFinset_card_le _)
  · exact fun _ ht => mem_toFinset.mpr (Finset.mem_filter.mp ht).2
  · intro t _ u _ e
    change b.2.1+b.2.2*t = b.2.1+b.2.2*u at e
    rcases sign with s|s <;> rw [s] at e <;> omega

theorem scalar_choice {n : ℕ} {path : Bool} {K : ℤ} {ok : Admissible}
    (h : Rich n K (edges path) ok) {used : Orders}
    (cap : ∀ e ∈ edges path, (used e).length ≤ n)
    (C : Finset Test) (hc : C.card ≤ 24)
    (tests : ∀ b ∈ C, b.1 ∈ edges path ∧ (b.2.2 = 1 ∨ b.2.2 = -1) ∧
      ∀ t, Within (K/10) t → Within (6*K) (b.2.1+b.2.2*t)) :
    ∃ t, Within (K/10) t ∧
      ∀ b ∈ C, ok b.1 (b.2.1+b.2.2*t) ∧ b.2.1+b.2.2*t ∉ used b.1 := by
  obtain ⟨T,size,ht⟩ := h C hc tests
  let bad (b : Test) := T.filter (fun t => b.2.1+b.2.2*t ∈ used b.1)
  have bd (b : Test) (hb : b ∈ C) : (bad b).card ≤ n :=
    (avoid_bound T used b (tests b hb).2.1).trans (cap _ (tests b hb).1)
  have le := (Finset.card_biUnion_le_card_mul C bad n bd).trans (Nat.mul_le_mul_right _ hc)
  obtain ⟨t,m,g⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (C.biUnion bad).card < T.card by omega)
  exact ⟨t,(ht _ m).1,fun b hb => ⟨(ht _ m).2 b hb,fun e =>
    g (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨m,e⟩⟩)⟩⟩

#print axioms scalar_choice

end Cut.MixRepair
