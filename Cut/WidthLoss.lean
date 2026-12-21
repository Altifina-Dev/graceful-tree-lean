import Cut.JoinRunRanks

/-!
The hinge loss and the number of edges cut along a path. Coordinates
are absolute. The two principal coordinates in Short and Arm are
relative to P. The last step of Arm reaches the anchor band.
-/

namespace Cut.Join.Grid.Width

open Finset

def charge (t a b : ℕ) := min (t - min a b) (max a b - t)
def cut (t a b : ℕ) := if min a b < t ∧ t ≤ max a b then 1 else 0
def loss (t : ℕ) (r : ℕ → ℕ) (n : ℕ) :=
  ∑ i ∈ range n, charge t (r i) (r (i+1))
def cuts (t : ℕ) (r : ℕ → ℕ) (n : ℕ) :=
  ∑ i ∈ range n, cut t (r i) (r (i+1))

structure Short (P L p q n : ℕ) (r : ℕ → ℕ) : Prop where
  start : r 0 = P+p
  finish : r (n+1) = P+q
  window : ∀ i, 1 ≤ i → i ≤ n → P ≤ r i ∧ inWindow L q 0 (r i-P)
  increasing : ∀ i, 1 ≤ i → i < n → r i ≤ r (i+1)

structure Arm (P L T R p q n : ℕ) (r : ℕ → ℕ) : Prop where
  start : r 0 = P+p
  positive : 1 ≤ n
  window : ∀ i, 1 ≤ i → i ≤ n → P ≤ r i ∧ inWindow L q (i-1) (r i-P)
  last : n = L*L+1 ∨ 2*L*T ≤ (2*L+2*n+1)*q
  below : r n < P+T
  anchor : P+T ≤ r (n+1) ∧ r (n+1) < P+T+R

variable {P L T R p q n t a b d : ℕ} {r : ℕ → ℕ}

theorem charge_le (t a b : ℕ) : charge t a b ≤ max a b - min a b := by
  unfold charge
  omega

theorem charge_cut (t a b : ℕ) (h : charge t a b ≠ 0) : cut t a b = 1 := by
  unfold charge at h
  unfold cut
  split <;> omega

theorem loss_le (h : ∀ i, i < n → charge t (r i) (r (i+1)) ≤ d) :
    loss t r n ≤ d * cuts t r n := by
  unfold loss cuts
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases e : charge t (r i) (r (i+1)) = 0
  · rw [e]; exact Nat.zero_le _
  · rw [charge_cut _ _ _ e,Nat.mul_one]
    exact h i (mem_range.mp hi)

theorem cuts_mono (h : ∀ i, i < n → r i ≤ r (i+1)) :
    cuts t r n ≤ 1 := by
  have aux (k : ℕ) (hk : k ≤ n) :
      cuts t r k + (if r k < t then 1 else 0) = (if r 0 < t then 1 else 0) := by
    induction k with
    | zero => simp [cuts]
    | succ k ih =>
      have := h k hk
      have := ih (by omega)
      unfold cuts at *
      rw [sum_range_succ]
      unfold cut at *
      split_ifs at * <;> omega
  have := aux n le_rfl
  split_ifs at this <;> omega

theorem cuts_succ (r : ℕ → ℕ) (t n : ℕ) :
    cuts t r (n+1) ≤ cuts t r n + 1 := by
  rw [cuts,cuts,sum_range_succ]
  unfold cut
  split <;> omega

theorem first_only (h : ∀ i, 1 ≤ i → i ≤ n+1 → t ≤ r i) :
    loss t r (n+1) ≤ t - r 0 := by
  unfold loss
  rw [sum_range_succ']
  have zero : ∑ i ∈ range n, charge t (r (i+1)) (r (i+1+1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    have := h (i+1) (by omega) (by omega)
    have := h (i+1+1) (by omega) (by omega)
    unfold charge
    omega
  rw [zero]
  have := h (0+1) (by omega) (by omega)
  unfold charge
  omega

theorem scaled_loss (h : ∀ i, i < n → L * charge t (r i) (r (i+1)) ≤ d) :
    L * loss t r n ≤ d * cuts t r n := by
  unfold loss cuts
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases e : charge t (r i) (r (i+1)) = 0
  · rw [e,Nat.mul_zero]; exact Nat.zero_le _
  · rw [charge_cut _ _ _ e,Nat.mul_one]
    exact h i (mem_range.mp hi)

namespace Short

variable (s : Short P L p q n r)
include s

theorem monotone (hp : p ≤ q) (i : ℕ) (hi : i < n) : r i ≤ r (i+1) := by
  by_cases h : i = 0
  · subst i
    have := (s.window (0+1) le_rfl hi).2.above
    rw [s.start]
    omega
  exact s.increasing i (by omega) hi

theorem count (hp : p ≤ q) (t : ℕ) : cuts t r (n+1) ≤ 2 :=
  (cuts_succ _ _ _).trans (Nat.add_le_add_right (cuts_mono (s.monotone hp)) _)

theorem early (ht : t ≤ P+q) : loss t r (n+1) ≤ t - (P+p) := by
  rw [← s.start]
  apply first_only
  intro i hi hj
  by_cases h : i = n+1
  · rwa [h,s.finish]
  have := (s.window i hi (by omega)).2.above
  omega

theorem late (hp : p ≤ q) (ht : P+q ≤ t) : L * loss t r (n+1) ≤ 2*q := by
  rw [Nat.mul_comm 2]
  refine (scaled_loss ?_).trans (Nat.mul_le_mul_left q (s.count hp _))
  have bound (i : ℕ) (hi : i ≤ n+1) : L*(r i-t) ≤ q := by
    by_cases hz : i = 0
    · rw [hz,s.start,Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero]; omega
    by_cases hn : i = n+1
    · rw [hn,s.finish,Nat.sub_eq_zero_of_le ht,Nat.mul_zero]; omega
    have h := (s.window i (by omega) (by omega)).2.first
    exact (Nat.mul_le_mul_left L (show r i-t ≤ r i-P-q by omega)).trans h
  intro i hi
  unfold charge
  cases le_total (r i) (r (i+1)) with
  | inl h => rw [max_eq_right h]; exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (bound _ hi)
  | inr h =>
    rw [max_eq_left h]
    exact (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (bound _ (by omega))

end Short

namespace Arm

variable (s : Arm P L T R p q n r)
include s

theorem monotone (hp : p ≤ q) (i : ℕ) (hi : i < n+1) : r i ≤ r (i+1) := by
  by_cases hz : i = 0
  · subst i
    have := (s.window (0+1) le_rfl s.positive).2.above
    rw [s.start]
    omega
  by_cases hn : i = n
  · subst i
    exact (le_of_lt s.below).trans s.anchor.1
  have := (s.window i (by omega) (by omega)).2.ordered
    (s.window (i+1) (by omega) (by omega)).2 (by omega)
  omega

theorem count (hp : p ≤ q) (t : ℕ) : cuts t r (n+1) ≤ 1 := cuts_mono (s.monotone hp)

theorem early (ht : t ≤ P+q) : loss t r (n+1) ≤ t - (P+p) := by
  rw [← s.start]
  apply first_only
  intro i hi hj
  by_cases h : i = n+1
  · have := (s.window n s.positive le_rfl).2.above
    have := s.below
    have := s.anchor.1
    rw [h]
    omega
  have := (s.window i hi (by omega)).2.above
  omega

theorem jump (ht : t ≤ P+T) (hu : t ≤ P+L*q) : L*(t-r n) ≤ 2*q := by
  have h := (s.window n s.positive le_rfl).2.1
  have hn := s.positive
  rw [show 2*L+2*(n-1) = 2*L+2*n-2 by omega] at h
  have a : (2*L+2*n+1)*q = (2*L+2*n-2)*q+3*q := by
    rw [← Nat.add_mul,show 2*L+2*n-2+3 = 2*L+2*n+1 by omega]
  have le : 2*L*(t-P) ≤ (2*L+2*n+1)*q := by
    rcases s.last with he | he
    · refine (Nat.mul_le_mul_left _ (show t-P ≤ L*q by omega)).trans ?_
      rw [← Nat.mul_assoc,Nat.mul_assoc 2 L L]
      exact Nat.mul_le_mul_right _ (by omega)
    · exact (Nat.mul_le_mul_left _ (show t-P ≤ T by omega)).trans he
  rw [a,Nat.mul_assoc 2 L] at le
  rw [Nat.mul_assoc 2 L] at h
  have hw := (s.window n s.positive le_rfl).1
  have h' := Nat.mul_le_mul_left L (show t-r n ≤ t-P-(r n-P) by omega)
  rw [Nat.mul_sub L (t-P)] at h'
  omega

theorem late (hp : p ≤ q) (hl : P+q ≤ t) (ht : t ≤ P+T) (hu : t ≤ P+L*q) :
    L * loss t r (n+1) ≤ 2*q := by
  refine (scaled_loss ?_).trans ((Nat.mul_le_mul_left (2*q) (s.count hp _)).trans_eq (Nat.mul_one _))
  intro i hi
  have le := s.monotone hp i hi
  by_cases hz : i = 0
  · subst i
    have h := (s.window (0+1) le_rfl s.positive).2.first
    refine (Nat.mul_le_mul_left L (show charge t (r 0) (r (0+1)) ≤ r (0+1)-P-q by
      unfold charge; omega)).trans (h.trans (by omega))
  by_cases hn : i = n
  · subst i
    refine (Nat.mul_le_mul_left _ ?_).trans (s.jump ht hu)
    unfold charge
    omega
  have h := (s.window i (by omega) (by omega)).2
  have h' := (s.window (i+1) (by omega) (by omega)).2
  rw [show i+1-1 = i-1+1 by omega] at h'
  have := (s.window i (by omega) (by omega)).1
  refine (Nat.mul_le_mul_left _ ?_).trans (h.next h')
  unfold charge
  omega

theorem crude (hp : p ≤ q) (t : ℕ) : loss t r (n+1) ≤ t-P := by
  refine (loss_le ?_).trans ((Nat.mul_le_mul_left (t-P) (s.count hp _)).trans_eq (Nat.mul_one _))
  intro i hi
  have h := s.monotone hp i hi
  have lo : P ≤ r i := by
    by_cases hz : i = 0
    · rw [hz,s.start]; omega
    exact (s.window i (by omega) (by omega)).1
  unfold charge
  omega

theorem anchored (hp : p ≤ q) (ht : P+T ≤ t) : loss t r (n+1) ≤ R := by
  refine (loss_le ?_).trans ((Nat.mul_le_mul_left R (s.count hp _)).trans_eq (Nat.mul_one _))
  intro i hi
  have h := s.monotone hp i hi
  have le : r (i+1) ≤ r (n+1) := by
    have aux (j : ℕ) (hj : i+1 ≤ j) (hn : j ≤ n+1) : r (i+1) ≤ r j := by
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (ih (by omega)).trans (s.monotone hp j hn)
    exact aux _ hi le_rfl
  have := s.anchor.2
  unfold charge
  omega

end Arm

#print axioms Short.early
#print axioms Short.late
#print axioms Arm.early
#print axioms Arm.late
#print axioms Arm.anchored

end Cut.Join.Grid.Width
