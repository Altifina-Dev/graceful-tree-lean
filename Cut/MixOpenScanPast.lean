import Cut.MixOpenScan

/-!
Each skipped right depth is the target of an earlier separate
payment. The time bound for those payments pays for the next
insertion into E, at a skip or at a path boundary.
-/

namespace Cut.MixOpen.Scan
open Finset
open scoped Classical

variable {L G x y : ℕ} {B : Finset ℕ} {E : Finset Pair} {r : ℕ → ℕ}

theorem boundary (m : (x+1)%L = 0) : x/L+1 ≤ (x+1)/L := by
  have eq := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero m)
  have low : L * (x/L) < L * ((x+1)/L) := by
    rw [eq]
    exact Nat.lt_succ_of_le (Nat.mul_div_le _ _)
  have := Nat.lt_of_mul_lt_mul_left low
  omega

theorem State.past (s : State L G B x y E r) {z : ℕ}
    (m : z ∈ targets E) (le : z ≤ y) : z ∈ targets (prefixAt E (4*y/3+1)) := by
  obtain ⟨e,he,rfl⟩ := mem_target.mp m
  have := s.early _ he
  exact mem_target.mpr ⟨e,mem_before.mpr ⟨he,by unfold total; omega⟩,rfl⟩

theorem State.bound (s : State L G B x y E r)
    (event : y ∈ targets E ∨ (x+1)%L = 0) :
    E.card+1 ≤ (x+1)/L + (prefixAt E (4*y/3+1)).card := by
  let W := entries x r ∪ targets (prefixAt E (4*y/3+1))
  have sub : range y ⊆ W := by
    intro z hz
    rcases mem_union.mp (s.fill hz) with p|p
    · exact mem_union_left _ p
    exact mem_union_right _ (s.past p (mem_range.mp hz).le)
  have size : W.card ≤ x + (prefixAt E (4*y/3+1)).card :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_range _).le) card_image_le)
  have := s.count
  have := s.ahead
  rcases event with m|m
  · have gain : range (y+1) ⊆ W := by
      rw [range_add_one]
      exact insert_subset (mem_union_right _ (s.past m le_rfl)) sub
    have := (card_range _).symm.le.trans (card_le_card gain)
    have : x/L ≤ (x+1)/L := Nat.div_le_div_right (by omega)
    omega
  have := (card_range _).symm.le.trans (card_le_card sub)
  have := boundary m
  omega

theorem State.next_count (s : State L G B x y E r)
    (event : y ∈ targets E ∨ (x+1)%L = 0) (large : 1024 ≤ L) :
    L*(E.card+1) ≤ 10*(x+y+1) := by
  apply (Nat.mul_le_mul_left _ (s.bound event)).trans
  rw [Nat.mul_add]
  have := Nat.mul_div_le (x+1) L
  have := s.few (4*y/3+1)
  have := s.limits large
  have := s.time large event
  omega

theorem State.can_pay (s : State L G B x y E r)
    (event : y ∈ targets E ∨ (x+1)%L = 0) (large : 1024 ≤ L) :
    L ≤ x+y ∧ 4*y < 3*(x+y) ∧ L*(E.card+1) ≤ 10*(x+y+1) :=
  ⟨(s.time large event).1,(s.time large event).2,s.next_count event large⟩

#print axioms State.can_pay

end Cut.MixOpen.Scan
