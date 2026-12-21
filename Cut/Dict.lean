import Cut.DictJoint
import Mathlib.Tactic.Linarith

/-!
A finite dictionary for the interval and window reserves. The number
of tags is at most H times the scale M. A fixed resource outside the
target costs at most C seeds, and each tag has at least M*C/c seeds.
For linear and quadratic candidate counts, C can be constant and
linear respectively. The incidence bound is independent of M and C.
-/

namespace Cut.Dict
open Finset

variable {A S R : Type*} [DecidableEq R]

structure Dense (P : Data A S R) (M H c C K b : ℕ) : Prop where
  tags : P.tags.card ≤ H*M
  targets : ∀ x, load P.tags P.target x ≤ K
  width : ∀ a ∈ P.tags, ∀ t ∈ P.seeds a, (P.row a t).card ≤ b
  covers : ∀ a ∈ P.tags, ∀ t ∈ P.seeds a, P.target a ⊆ P.row a t
  hit : ∀ a ∈ P.tags, ∀ x, load (P.seeds a) (P.extra a) x ≤ C
  count : ∀ a ∈ P.tags, M*C ≤ c*(P.seeds a).card
  pos : 0 < c
  unit : 0 < C

/-- B bounds the number of chosen rows using a resource outside their
target. K*L further uses are allowed inside the target. -/
def bound (H c L b : ℕ) := 2*c*H*(L*b)+1

variable {P : Data A S R} {M H c C K b L : ℕ}

theorem Dense.supply (h : Dense P M H c C K b) (large : 2*c*(1+L*b+L) ≤ M) :
    Supply P L b C (bound H c L b) (M/(2*c)+1) := by
  let F := M/(2*c)+1
  have hc := h.pos
  have hd : 0 < 2*c := by omega
  have top : M ≤ 2*c*F := Nat.le_of_lt (Nat.lt_mul_div_succ _ hd)
  have room : c*(F+L*b+L) ≤ M := by
    have low := Nat.mul_div_le M (2*c)
    unfold F
    linarith only [low,large]
  refine ⟨h.width,h.covers,h.hit,?_,by unfold bound; omega,?_⟩
  · intro a ha
    apply Nat.le_of_mul_le_mul_left _ hc
    have spare := Nat.le_mul_of_pos_right L h.unit
    have weight := Nat.mul_le_mul_right C room
    have slack := Nat.mul_le_mul_left c spare
    change c*((F+L*b)*C+L) ≤ c*(P.seeds a).card
    linarith only [weight,slack,h.count a ha]
  · have size := Nat.mul_le_mul_right (L*b)
      (h.tags.trans (Nat.mul_le_mul_left H top))
    change P.tags.card*(L*b) ≤ F*(2*c*H*(L*b)+1)
    linarith only [size,Nat.zero_le F]

variable [DecidableEq A] [DecidableEq S]

/-- At each tag select L alternatives disjoint away from their target,
with a uniform total incidence bound. Requests can be made after the
dictionary is fixed. -/
theorem dictionary (h : Dense P M H c C K b) (large : 2*c*(1+L*b+L) ≤ M) :
    ∃ D : A → Finset S, Library P L b (bound H c L b) D ∧
      (∀ x, degree P.tags D P.row x ≤ bound H c L b + K*L) ∧
      ∀ Q ⊆ P.tags, (Q.card-1)*b < L → Compatible Q P.target →
        ∃ f : Q → S, (∀ a : Q, f a ∈ D a) ∧
          ∀ a j : Q, a ≠ j → Disjoint (P.row a (f a)) (P.row j (f j)) := by
  obtain ⟨D,lib⟩ := (h.supply large).build
  exact ⟨D,lib,lib.incidence h.targets,fun _ => lib.simultaneous⟩

/-- Six simultaneous requests, each using at most seven physical
positions. The fixed constants also cover the triangle case. -/
theorem reserve (h : Dense P M H c C K 7) (large : 802*c ≤ M) :
    ∃ D : A → Finset S, Library P 50 7 (bound H c 50 7) D ∧
      (∀ x, degree P.tags D P.row x ≤ 700*c*H+1+50*K) ∧
      ∀ Q ⊆ P.tags, Q.card ≤ 6 → Compatible Q P.target →
        ∃ f : Q → S, (∀ a : Q, f a ∈ D a) ∧
          ∀ a j : Q, a ≠ j → Disjoint (P.row a (f a)) (P.row j (f j)) := by
  have big : 2*c*(1+50*7+50) ≤ M := by linarith only [large]
  obtain ⟨D,lib⟩ := (h.supply big).build
  refine ⟨D,lib,?_,fun _ hs ht hp => lib.six hs ht hp le_rfl le_rfl⟩
  intro x
  have hv := lib.incidence h.targets x
  unfold bound at hv
  linarith only [hv]

#print axioms dictionary
#print axioms reserve

end Cut.Dict
