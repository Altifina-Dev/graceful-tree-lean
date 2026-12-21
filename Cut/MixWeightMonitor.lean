import Cut.MixWeightScores

/-! A finite list of score functions for the simultaneous
selection. They can be used as their own indices. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

abbrev Statistic (C V W : Type*) := C → Result V W → ℕ

def monitor (M : ℕ) : Finset (Statistic C V W) :=
  insert P.orderScore (insert P.volumeScore
    (((range (M+1)).image P.parentScore) ∪ ((range (M+1)).image P.highScore)))

def pay (a : Statistic C V W) (e : Σ _ : C, Result V W) : ℝ := a e.1 e.2

def earned (rows : List (Σ _ : C, Result V W)) (a : Statistic C V W) :=
  (rows.map (pay a)).sum

def counted (rows : List (Σ _ : C, Result V W)) (a : Statistic C V W) :=
  (rows.map (fun e => a e.1 e.2)).sum

omit [Fintype V] [DecidableEq V] [Fintype W] in
theorem earned_eq (rows : List (Σ _ : C, Result V W)) (a : Statistic C V W) :
    earned rows a = (counted rows a : ℝ) := by
  induction rows with
  | nil => simp [earned,counted]
  | cons e l ih =>
    rw [earned,counted,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      Nat.cast_add]
    exact congrArg (_ + ·) ih

theorem monitor_size {M : ℕ} (a : 0 < M) : (P.monitor M).card ≤ 10*M := by
  let s := (range (M+1)).image P.parentScore
  let t := (range (M+1)).image P.highScore
  have b : s.card ≤ M+1 := card_image_le.trans_eq (card_range _)
  have c : t.card ≤ M+1 := card_image_le.trans_eq (card_range _)
  have := card_union_le s t
  have := card_insert_le P.volumeScore (s ∪ t)
  apply le_trans (card_insert_le P.orderScore (insert P.volumeScore (s ∪ t)))
  omega

theorem monitor_bound {M k : ℕ} (b : P.Bounded k) (s : Statistic C V W) (h : s ∈ P.monitor M)
    (e : Σ _ : C, Result V W) : |pay s e| ≤ k := by
  rw [pay,abs_of_nonneg (by positivity)]
  apply Nat.cast_le.mpr
  rw [monitor,mem_insert,mem_insert,mem_union] at h
  rcases h with rfl|rfl|m|m
  · exact (b _).1
  · exact score_bound _ _ (fun i => (P.windows_size i).trans (b i).1) _ _
  · obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact score_bound _ _ (fun i => (P.windows_size i).trans (b i).1) _ _
  obtain ⟨j,_,rfl⟩ := mem_image.mp m
  exact score_bound _ _ (fun i => (b i).2) _ _

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def Recorded (M : ℕ) (keep : C → Result V W → Prop) (scale error : ℝ)
    (rows : List (Σ _ : C, Result V W)) :=
  ∀ s ∈ P.monitor M, |earned rows s - P.valueSum scale keep s| ≤ error

variable {P} {M : ℕ} {keep : C → Result V W → Prop} {scale error : ℝ}
    {rows : List (Σ _ : C, Result V W)}

theorem Recorded.read (r : P.Recorded M keep scale error rows)
    {s : Statistic C V W} (m : s ∈ P.monitor M) :
    P.valueSum scale keep s ≤ counted rows s + error := by
  have t := (abs_le.mp (r s m)).1
  rw [earned_eq] at t
  linarith only [t]

#print axioms monitor_size
#print axioms monitor_bound
#print axioms Recorded.read
end Plan

end Cut.MixWeight
