import Cut.MixWeightInputs

/-! Any further removal of rows costs at most the deleted mass
times the score bound. The sum is written over the actual
component and realization pairs with their scaled masses. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

variable {A : Type*}
variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def deleted (keep : C → Result V W → Prop) :=
  ∑ i, P.weight i (fun z => ¬keep i z)

def valueSum (t : ℝ) (keep : C → Result V W → Prop)
    (score : C → Result V W → ℕ) :=
  ∑ e ∈ univ.sigma (fun i => (P.rows i).filter (keep i)),
    t * P.repaired.mass e.2 * (score e.1 e.2 : ℝ)

def fullSum (score : C → Result V W → ℕ) :=
  ∑ i, ∑ z ∈ P.rows i, P.repaired.mass z * (score i z : ℝ)

theorem trimmed {t : ℝ} (small : t ≤ 1) (keep : C → Result V W → Prop)
    (score : C → Result V W → ℕ) {k : ℕ} (size : ∀ i z, score i z ≤ k) :
    t*P.fullSum score ≤ P.valueSum t keep score + k*P.deleted keep := by
  rw [valueSum,fullSum,deleted,sum_sigma,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [weight,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  have nn := P.row_nonneg hz
  by_cases a : keep i z
  · simp [a,mul_assoc]
  simp only [if_neg a,MixMenu.hit_true a,mul_one,zero_add]
  refine le_trans (mul_le_of_le_one_left (mul_nonneg nn (Nat.cast_nonneg _)) small) ?_
  rw [mul_comm (k : ℝ)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (size i z)) nn

def score (s : C → Finset A) (F : A → Result V W → Prop) (i : C) (z : Result V W) :=
  ((s i).filter (fun a => F a z)).card

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C] in
theorem score_bound (s : C → Finset A) (F : A → Result V W → Prop)
    {k : ℕ} (b : ∀ i, (s i).card ≤ k) (i : C) (z : Result V W) :
    score s F i z ≤ k :=
  (card_filter_le _ _).trans (b i)

theorem full_score (s : C → Finset A) (F : A → Result V W → Prop) :
    P.fullSum (score s F) = ∑ i, ∑ a ∈ s i, P.weight i (F a) := by
  unfold fullSum weight
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := s i)]
  apply sum_congr rfl
  intro z _
  rw [← mul_sum]
  apply congrArg (_ * ·)
  simp [score,MixMenu.hit,sum_boole]

theorem full_owner (s : C → Finset A) (F : A → Result V W → Prop)
    (u : Finset A) (owner : A → C)
    (part : ∀ i, ∀ a, a ∈ s i ↔ a ∈ u ∧ owner a = i) :
    P.fullSum (score s F) = ∑ a ∈ u, P.weight (owner a) (F a) := by
  rw [P.full_score,← P.fiber_total u owner F]
  apply sum_congr rfl
  intro i _
  congr 1
  ext a
  rw [mem_filter,part]

#print axioms trimmed
#print axioms full_owner
end Plan

end Cut.MixWeight
