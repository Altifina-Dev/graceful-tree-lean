import Cut.WidthLoss

/-!
Comparison between each capped stretch of the outer grid and the
straddling costs of the chain starting there. Very distant children
contribute exactly zero after subtracting the first edge.
-/

namespace Cut.Join.Grid.Width

open Finset

def gain (a p q : ℕ) := min q a - min p a
def due (a p q : ℕ) := if q ≤ a then q-p else 0
def cost (L a q : ℕ) :=
  (if q ≤ a then (4*a)/L else 0) + (if q ≤ a/L then 2*a else 0)
def capBound (a q : ℕ) := if q ≤ 2*a then a else 0

structure Controlled (L a p q c : ℕ) : Prop where
  lower : due a p q + c ≤ gain a p q + cost L a q
  upper : gain a p q ≤ c + capBound a q

variable {P L T R p q n n' t a b d : ℕ} {r r' : ℕ → ℕ}

theorem first_charge (h : r 0 = P+p) (hs : P+q ≤ r 1) (far : 2*a < q) :
    gain a p q ≤ loss (P+a) r (n+1) := by
  rw [loss,sum_range_succ']
  apply le_trans _ (Nat.le_add_left _ _)
  rw [h,show 0+1 = 1 by rfl]
  unfold gain charge
  omega

theorem before_child (h : d ≤ a-p) (hs : 2*a < q → gain a p q ≤ d)
    (ht : a < q) : Controlled L a p q d := by
  constructor
  · unfold due gain
    split <;> omega
  · unfold capBound
    split
    · unfold gain; omega
    · exact (hs (by omega)).trans (Nat.le_add_right _ _)

theorem after_child (ht : q ≤ a) (hp : p ≤ q) (h : d ≤ cost L a q) :
    Controlled L a p q d := by
  constructor
  · rw [due,if_pos ht]
    unfold gain
    omega
  · unfold gain capBound
    split <;> omega

theorem regular_cost (hl : 0 < L) (ht : q ≤ a) (h : L*d ≤ 4*q) :
    d ≤ cost L a q := by
  rw [cost,if_pos ht]
  apply le_trans _ (Nat.le_add_right _ _)
  rw [Nat.le_div_iff_mul_le hl,Nat.mul_comm]
  omega

theorem Short.control (s : Short P L p q n r) (hp : p ≤ q) (hl : 0 < L) (t : ℕ) :
    Controlled L (t-P) p q (loss t r (n+1)) := by
  by_cases ht : P+q ≤ t
  · exact after_child (by omega) hp (regular_cost hl (by omega) ((s.late hp ht).trans (by omega)))
  have he := s.early (le_of_not_ge ht)
  by_cases h : t-P < q
  · apply before_child (by omega) _ h
    intro far
    by_cases hz : t < P
    · unfold gain; omega
    have hs : P+q ≤ r 1 := by
      by_cases hn : n = 0
      · simpa [hn] using s.finish.ge
      have := (s.window 1 le_rfl (by omega)).2.above
      omega
    have e := first_charge (a := t-P) (n := n) s.start hs far
    rwa [Nat.add_sub_of_le (by omega : P ≤ t)] at e
  exact after_child (by omega) hp (by omega)

theorem Arm.control (s : Arm P L T R p q n r) (u : Arm P L T R q q n' r')
    (hp : p ≤ q) (hl : 0 < L) (ht : t ≤ P+T) :
    Controlled L (t-P) p q (loss t r (n+1) + loss t r' (n'+1)) := by
  by_cases ha : P+q ≤ t
  · apply after_child (by omega) hp
    by_cases large : t ≤ P+L*q
    · apply regular_cost hl (by omega)
      rw [Nat.mul_add]
      have := s.late hp ha ht large
      have := u.late le_rfl ha ht large
      omega
    have tiny : q ≤ (t-P)/L := by
      rw [Nat.le_div_iff_mul_le hl,Nat.mul_comm]
      omega
    rw [cost,if_pos tiny]
    have := s.crude hp t
    have := u.crude le_rfl t
    omega
  have he := s.early (le_of_not_ge ha)
  have he' := u.early (le_of_not_ge ha)
  have hq := (s.window 1 le_rfl s.positive).2.above
  by_cases h : t-P < q
  · apply before_child (by omega) _ h
    intro far
    by_cases hz : t < P
    · unfold gain; omega
    have e := first_charge (a := t-P) (n := n) s.start (by omega : P+q ≤ r 1) far
    rw [Nat.add_sub_of_le (by omega : P ≤ t)] at e
    omega
  exact after_child (by omega) hp (by omega)

theorem Short.anchored (s : Short P L p q n r) (hp : p ≤ q)
    (ht : P+q ≤ t) (inside : ∀ i, 1 ≤ i → i ≤ n → r i ≤ t) : loss t r (n+1) = 0 := by
  have le (i : ℕ) (hi : i ≤ n+1) : r i ≤ t := by
    by_cases hz : i = 0
    · rw [hz,s.start]; omega
    by_cases hn : i = n+1
    · rwa [hn,s.finish]
    exact inside _ (by omega) (by omega)
  apply Finset.sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  have := le i (by omega)
  have := le (i+1) (by omega)
  unfold charge
  omega

#print axioms Short.control
#print axioms Arm.control
#print axioms Short.anchored

end Cut.Join.Grid.Width
