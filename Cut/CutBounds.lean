import Cut.Reduction

/-!
The cut and the labeling really attain the stated minimum. Use
the same two constants for the sparse-leaf and square-root-scale
bounds. Divisions in the display are floors, which are exact
for inequalities with an integer on the left.
-/

namespace Cut
open G57

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Budget.minimum {b : ℕ} (a : Budget G b) :
    ∃ r : ℕ, sigma G = ↑r ∧ Attains G r ∧ r*(Fintype.card V-1) ≤ b := by
  classical
  obtain ⟨k,att,le⟩ := a
  have h : ∃ r, Attains G r := ⟨k,att⟩
  refine ⟨Nat.find h,?_,Nat.find_spec h,
    (Nat.mul_le_mul_right _ (Nat.find_min' h att)).trans le⟩
  exact dif_pos h

def CutBounds : Prop :=
  ∃ C N₀ : ℕ, 0 < C ∧ 0 < N₀ ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → ∀ N : ℕ, Fintype.card V = N+1 → N₀ ≤ N →
      ∃ (f : Label V) (j r : ℕ), Realizes G f ∧ j < N ∧ misses G f j = r ∧
        sigma G = ↑r ∧ r*N ≤ C*skeletonEdges G^2 ∧
        C*skeletonEdges G^2 ≤ 4*C*leaves G^2 ∧
        (∀ k : ℕ, 4*C*k*leaves G ≤ N → k*r ≤ leaves G) ∧
        (∀ k : ℕ, leaves G^2 ≤ k*N → r ≤ 4*C*k)

theorem Quantitative.bounds (th : Quantitative.{u}) : CutBounds.{u} := by
  obtain ⟨C,N₀,cp,np,h⟩ := th
  refine ⟨C,N₀,cp,np,?_⟩
  intro V _ G _ tree N size large
  obtain ⟨a,b⟩ := h G tree (by omega)
  obtain ⟨r,val,⟨f,j,good,range,miss⟩,le⟩ := a.minimum
  rw [size,Nat.add_sub_cancel] at le
  have pos := np.trans_le large
  refine ⟨f,j,r,good,by omega,miss,val,le,b,?_,?_⟩
  · intro k small
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      k*r*N ≤ k*(4*C*leaves G^2) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (le.trans b)
      _ = leaves G * (4*C*k*leaves G) := by ring
      _ ≤ leaves G * N := Nat.mul_le_mul_left _ small
  intro k small
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc (4*C)]
  exact le.trans (b.trans (Nat.mul_le_mul_left _ small))

#print axioms Quantitative.bounds

end Cut
