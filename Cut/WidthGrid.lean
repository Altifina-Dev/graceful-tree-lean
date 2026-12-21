import Cut.WidthPoint
import Cut.JoinEarlyGrid

/-!
Summing the hinge estimates over the outer grid. Separation is used
only on the child ranks. Indeed the parents of many chains can agree.
-/

namespace Cut.Join.Grid.Width

open Finset G57

variable {m K J B E h g N W a : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    (I : Initial L p K J B E h g N)

def spans (a : ℕ) :=
  ∑ x ∈ I.children false, gain a (I.outerCoord (I.parent x)) (I.outerCoord x)
def earned (a : ℕ) :=
  ∑ x ∈ I.children false, due a (I.outerCoord (I.parent x)) (I.outerCoord x)
def losses (W a : ℕ) :=
  ∑ x ∈ I.children false, cost W a (I.outerCoord x)

theorem grid_count (hb : 0 < B*B) (a : ℕ) :
    B*B * ((I.children false).filter (fun x => I.outerCoord x ≤ a)).card ≤ a := by
  let A := (I.children false).filter (fun x => I.outerCoord x ≤ a)
  let f := fun x => I.outerCoord x / (B*B)
  have size : A.card ≤ (Icc 1 (a/(B*B))).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      have lo : I.outerCoord (I.parent x) + B*B ≤ I.outerCoord x :=
        I.spaced.order _ (I.mem_children.mp hx).2
      exact mem_Icc.mpr ⟨Nat.div_pos (by omega) hb,Nat.div_le_div_right he⟩
    · intro x hx y hy eq
      have gap (x y) (le : I.outerCoord x + B*B ≤ I.outerCoord y) : f x < f y := by
        have hle := Nat.div_le_div_right (c := B*B) le
        rw [Nat.add_div_right _ hb] at hle
        exact hle
      by_contra hn
      have h₁ := (I.mem_children.mp (mem_filter.mp hx).1).1
      have h₂ := (I.mem_children.mp (mem_filter.mp hy).1).1
      have z : separated (B*B) (I.outerCoord x) (I.outerCoord y) :=
        I.spaced.vertices _ _ (h₁.trans h₂.symm) hn
      exact z.elim (fun h => (gap x y h).ne eq) (fun h => (gap y x h).ne eq.symm)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at size
  exact (Nat.mul_le_mul_left _ size).trans (Nat.mul_div_le _ _)

theorem grid_sum (hb : 0 < B*B) (a c : ℕ) :
    B*B * (∑ x ∈ I.children false, if I.outerCoord x ≤ a then c else 0) ≤ a*c := by
  rw [← sum_filter,sum_const,smul_eq_mul,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (grid_count I hb a)

theorem pay (hb : 0 < B*B) (a W : ℕ) :
    W * (B*B * losses I W a) ≤ 6*(a*a) := by
  unfold losses cost
  rw [sum_add_distrib,Nat.mul_add,Nat.mul_add]
  have low := Nat.mul_le_mul_left W (grid_sum I hb a (4*a/W))
  have hi := Nat.mul_le_mul_left W (grid_sum I hb (a/W) (2*a))
  rw [Nat.mul_left_comm W a] at low
  rw [← Nat.mul_assoc W (a/W)] at hi
  have h₁ := low.trans (Nat.mul_le_mul_left a (Nat.mul_div_le (4*a) W))
  have h₂ := hi.trans (Nat.mul_le_mul_right (2*a) (Nat.mul_div_le a W))
  refine (Nat.add_le_add h₁ h₂).trans_eq ?_
  ring

theorem credit (a : ℕ) :
    prefixSpan I.side I.parent I.z I.v (B*B) a ≤ earned I a := by
  let A := univ.filter (fun x => I.side x = false ∧ x ≠ I.v ∧ B*B*I.z x ≤ a)
  let f := fun x => B*B * span I.parent I.z x
  have hz : ∑ x ∈ A, f x = ∑ x ∈ A.filter (fun x => I.parent x ≠ x), f x := by
    conv => rhs; rw [sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases eq : I.parent x = x
    · simp [f,span,eq]
    · rw [if_pos eq]
  have sub : A.filter (fun x => I.parent x ≠ x) ⊆ I.children false := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    exact I.mem_children.mpr ⟨(mem_filter.mp hx).2.1,hn⟩
  change (∑ x ∈ A, f x) ≤ _
  rw [hz]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    (f := fun x => due a (I.outerCoord (I.parent x)) (I.outerCoord x)))
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨_,_,hne,le⟩ := mem_filter.mp (mem_filter.mp hx).1
  simp only [f,span,Initial.outerCoord,move,if_neg hne,if_neg (I.leaf.leaf _),
    due,if_pos le,Nat.mul_sub,le_refl]

structure Control (W a : ℕ) (c : Principal m → ℕ) : Prop where
  each : ∀ x ∈ I.children false,
    Controlled W a (I.outerCoord (I.parent x)) (I.outerCoord x) (c x)

variable {I} {c : Principal m → ℕ}

theorem Control.low (hc : Control I W a c) :
    earned I a + (∑ x ∈ I.children false, c x) ≤ spans I a + losses I W a := by
  rw [earned,spans,losses,← sum_add_distrib,← sum_add_distrib]
  exact Finset.sum_le_sum fun x hx => (hc.each _ hx).lower

theorem Control.high (hc : Control I W a c) (hb : 0 < B*B) :
    B*B * spans I a ≤ B*B * (∑ x ∈ I.children false, c x) + 2*(a*a) := by
  have h := Nat.mul_le_mul_left (B*B) (Finset.sum_le_sum
    (s := I.children false) (f := fun x => gain a (I.outerCoord (I.parent x)) (I.outerCoord x))
    (g := fun x => c x + capBound a (I.outerCoord x)) (fun x hx => (hc.each _ hx).upper))
  rw [sum_add_distrib,Nat.mul_add] at h
  apply h.trans
  rw [← Nat.mul_assoc 2]
  exact Nat.add_le_add_left (grid_sum I hb (2*a) a) _

#print axioms grid_count
#print axioms pay
#print axioms credit
#print axioms Control.low
#print axioms Control.high

end Cut.Join.Grid.Width
