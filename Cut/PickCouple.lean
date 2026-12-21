import Cut.PickMean

/-!
Expose the same later proposals in two copies of the process.
Differences can spread only along a row touching an existing
difference, and each object has bounded total proposal rate.
-/

namespace Cut.Pick.Table

open Finset
open scoped Classical
noncomputable section

variable {V R : Type*} [DecidableEq V] {P : Table V R}
    {s t : State V R} {a : R → ℝ} {C A K : ℝ} {b : ℕ} {e : R} {U : Finset V}

def Agree (s t : State V R) (U : Finset V) :=
  ∀ x, x ∉ U → (x ∈ s.1 ↔ x ∈ t.1)

def gap (a : R → ℝ) (A : ℝ) (s t : State V R) (U : Finset V) :=
  |score a s - score a t| + A*U.card

def Smooth (f : State V R → ℝ) (a : R → ℝ) (A K : ℝ) :=
  ∀ s t U, Agree s t U → |f s - f t| ≤ K * gap a A s t U

omit [DecidableEq V] in
theorem gap_nonneg (a : R → ℝ) (h : 0 ≤ A) (s t : State V R) (U : Finset V) :
    0 ≤ gap a A s t U := by unfold gap; positivity

theorem Agree.same (h : Agree s t U) (clear : Disjoint U (P.row e)) :
    Agree (P.takeRow s e) (P.takeRow t e) U ∧
    score a (P.takeRow s e) - score a (P.takeRow t e) = score a s - score a t := by
  have eq : P.row e ⊆ s.1 ↔ P.row e ⊆ t.1 := by
    have same (x) (hx : x ∈ P.row e) := h x (disjoint_right.mp clear hx)
    exact ⟨fun h x hx => (same _ hx).mp (h hx),fun h x hx => (same _ hx).mpr (h hx)⟩
  by_cases hit : P.row e ⊆ s.1
  · rw [takeRow,if_pos hit,takeRow,if_pos (eq.mp hit)]
    refine ⟨fun x hx => ?_,by simp [score]⟩
    simp only [mem_sdiff,h x hx]
  rw [takeRow,if_neg hit,takeRow,if_neg (mt eq.mpr hit)]
  exact ⟨h,rfl⟩

theorem Agree.more (P : Table V R) (h : Agree s t U) (e : R) :
    Agree (P.takeRow s e) (P.takeRow t e) (U ∪ P.row e) := by
  intro x hx
  obtain ⟨hu,he⟩ := not_or.mp (mt mem_union.mpr hx)
  unfold takeRow
  split <;> split <;> simp [he,h x hu]

theorem Test.change (h : P.Test a A) (he : e ∈ P.rows) (s t : State V R) :
    |score a (P.takeRow s e) - score a (P.takeRow t e)| ≤
      |score a s - score a t| + A := by
  have diff : |a e * (alive (P.row e) s - alive (P.row e) t)| ≤ A := by
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) _).trans (h.bound _ he)
    unfold alive
    split <;> split <;> norm_num
  have eq : score a (P.takeRow s e) - score a (P.takeRow t e) =
      score a s - score a t + a e * (alive (P.row e) s - alive (P.row e) t) := by
    linarith only [gain a P s e,gain a P t e]
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add le_rfl diff)

def touch (P : Table V R) (U : Finset V) : Option R → ℝ
  | none => 0
  | some e => if Disjoint U (P.row e) then 0 else 1

theorem Smooth.row {f : State V R → ℝ} (smooth : Smooth f a A K)
    (test : P.Test a A) (hk : 0 ≤ K) (h : Agree s t U)
    (he : e ∈ P.rows) (size : (P.row e).card ≤ b) :
    |f (P.takeRow s e) - f (P.takeRow t e)| ≤
      K * gap a A s t U + K*A*(b+1)*P.touch U (some e) := by
  by_cases clear : Disjoint U (P.row e)
  · obtain ⟨stable,eq⟩ := h.same (a := a) clear
    have := smooth _ _ _ stable
    unfold gap at this ⊢
    rw [eq] at this
    simpa [touch,clear] using this
  rw [touch,if_neg clear,mul_one]
  have size' : ((U ∪ P.row e).card : ℝ) ≤ U.card+b := by
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left size U.card)
  have ext : gap a A (P.takeRow s e) (P.takeRow t e) (U ∪ P.row e) ≤
      gap a A s t U + A*(b+1) := by
    unfold gap
    linarith only [test.change he s t,mul_le_mul_of_nonneg_left size' test.nonneg]
  exact ((smooth _ _ _ (h.more P e)).trans
    (mul_le_mul_of_nonneg_left ext hk)).trans_eq (by ring)

end
end Cut.Pick.Table
