import Cut.MixOpenFragments

/-!
Number each fragment from 0 to 17. The opening path occupies
positions 6 to 12 of fragment zero, with its extra payment
at position 13. In each other fragment the right vertex takes
position 12 and the possible neighbors use 11 and 13.
-/

namespace Cut.MixOpen
open Finset
open scoped Classical

def firstL (x : ℕ) := if x = 0 then 9 else if x = 1 then 11 else 7

def firstR (y : ℕ) := if y = 0 then 8 else if y = 1 then 10 else if y = 2 then 6 else 12

def wing (i : ℕ) := if i%4 = 1 then 13 else 11

def beside (j k : ℕ) := j+1 = k ∨ k+1 = j

theorem launch : ∀ i ∈ firsts 2, ∀ j ∈ range 4,
    beside (firstL i) (firstR j) ↔ (i,j) ∈ lead 2 := by unfold beside; decide

theorem firstL_range : ∀ i ∈ firsts 2, 7 ≤ firstL i ∧ firstL i ≤ 11 ∧ firstL i % 2 = 1 :=
  by decide

theorem firstR_range : ∀ j ∈ range 4, 6 ≤ firstR j ∧ firstR j ≤ 12 ∧ firstR j % 2 = 0 :=
  by decide

theorem firstL_inj : Set.InjOn firstL (firsts 2) := by
  have yes : ∀ i ∈ firsts 2, ∀ j ∈ firsts 2, firstL i = firstL j → i = j := by decide
  exact fun _ a _ b => yes _ a _ b

theorem firstR_inj : Set.InjOn firstR (range 4) := by
  have yes : ∀ i ∈ range 4, ∀ j ∈ range 4, firstR i = firstR j → i = j := by decide
  exact fun _ a _ b => yes _ a _ b

theorem wing_inj {i j : ℕ} (a : back i = back j) (b : wing i = wing j) : i = j := by
  by_contra e
  have t := back_pair a e
  unfold wing at b
  unfold back at *
  split at b <;> split at b <;> omega

theorem wing_free {i : ℕ} (a : back i % 3 ≠ 0) : wing i = 11 := by
  unfold wing
  refine if_neg ?_
  unfold back at a
  intro e
  have z : 3*i/4 = 3*(i/4) := by omega
  rw [z] at a
  omega

inductive LeftCell (L S : ℕ) (u f : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop
  | start {x} (hx : x ∈ firsts 2) : LeftCell L S u f x 0 (firstL x)
  | billAt {i} (m : i ∈ indices L S) :
      LeftCell L S u f (bill L 2 u i) (back i) (wing i)
  | gap {h} (m : h ∈ gaps 2 S u) : LeftCell L S u f (left L h (f h)) (f h) 13

inductive RightCell (L S : ℕ) : ℕ → ℕ → ℕ → Prop
  | start {x} (hx : x ∈ range 4) : RightCell L S x 0 (firstR x)
  | station {i} (m : i ∈ indices L S) : RightCell L S (spur L i) i 12

variable {L S D x y i j k l : ℕ} {u f : ℕ → ℕ}

theorem LeftCell.bounds (a : Choices L 2 S (gaps 2 S u) f) (z : LeftCell L S u f x i j) :
    i ≤ extent L S ∧ 7 ≤ j ∧ j ≤ 13 ∧ j%2 = 1 := by
  cases z with
  | start h =>
    have := firstL_range _ h
    omega
  | billAt h =>
    have := mem_Icc.mp h
    unfold back wing
    split <;> omega
  | gap h =>
    have := mem_Icc.mp (a.good _ h).inside
    omega

theorem RightCell.bounds (z : RightCell L S x i j) :
    i ≤ extent L S ∧ 6 ≤ j ∧ j ≤ 12 ∧ j%2 = 0 := by
  cases z with
  | start h =>
    have := firstR_range _ h
    omega
  | station h =>
    have := mem_Icc.mp h
    omega

theorem LeftCell.extras_mem (z : LeftCell L S u f x i j) : x ∈ extras L 2 S u f := by
  cases z with
  | start h => exact mem_union_left _ (mem_union_left _ h)
  | billAt h =>
    exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (by simpa [special] using h)))
  | gap h => exact mem_union_right _ (mem_image_of_mem (fun j => left L j (f j)) h)

theorem left_cells (h : x ∈ extras L 2 S u f) : ∃ i j, LeftCell L S u f x i j := by
  rcases mem_union.mp h with m|m
  · rcases mem_union.mp m with t|t
    · exact ⟨_,_,.start t⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp t
    exact ⟨_,_,.billAt (special_sub hb)⟩
  obtain ⟨b,hb,rfl⟩ := mem_image.mp m
  exact ⟨_,_,.gap hb⟩

#print axioms launch
#print axioms wing_inj

end Cut.MixOpen
