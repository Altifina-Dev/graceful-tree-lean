import Cut.Dict
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod

/-!
Interval repair rows. Each tag is a column and an actual integer.
Complete a prescribed value by splitting the negative displacement in
two near its midpoint, omitting both short intervals of seeds that put
a companion too close to the actual origin.
-/

namespace Cut.Dict.Triangle
open Finset

inductive Col where
  | x | y | z
  deriving DecidableEq

namespace Col

def next : Col → Col
  | x => y
  | y => z
  | z => x

def prev : Col → Col
  | x => z
  | y => x
  | z => y

def center (M : ℕ) : Col → ℤ
  | x | y => (M : ℤ)/100
  | z => -2*((M : ℤ)/100)

theorem ordered (c : Col) : c ≠ c.next ∧ c ≠ c.prev ∧ c.next ≠ c.prev := by
  cases c <;> decide

theorem total (M : ℕ) (c : Col) : c.center M + c.next.center M + c.prev.center M = 0 := by
  cases c <;> simp only [next,prev,center] <;> omega

theorem small (M : ℕ) (c : Col) : 50*|c.center M| ≤ M := by
  cases c <;> simp only [center,abs_eq_max_neg] <;> omega

end Col

abbrev Tag := Col × ℤ

def disp (M : ℕ) (v : Tag) : ℤ := v.2-v.1.center M
def left (M : ℕ) (v : Tag) := v.1.next.center M + (-disp M v)/2
def right (M : ℕ) (v : Tag) := v.1.prev.center M - disp M v - (-disp M v)/2
def first (M : ℕ) (v : Tag) (u : ℤ) : Tag := (v.1.next,left M v+u)
def second (M : ℕ) (v : Tag) (u : ℤ) : Tag := (v.1.prev,right M v-u)

def row (M : ℕ) (v : Tag) (u : ℤ) : Finset Tag := {v, first M v u, second M v u}

def tags (M K : ℕ) : Finset Tag :=
  (({Col.x,Col.y,Col.z} : Finset Col) ×ˢ (Icc (-(M : ℤ)) M)).filter
    (fun v => (K : ℤ) ≤ 1000*|v.2|)

def seeds (M K : ℕ) (v : Tag) : Finset ℤ :=
  (Icc (-((K : ℤ)/200)) ((K : ℤ)/200)).filter (fun u =>
    (K : ℤ) ≤ 1000*|(first M v u).2| ∧ (K : ℤ) ≤ 1000*|(second M v u).2|)

def system (M K : ℕ) : Data Tag ℤ Tag :=
  ⟨tags M K,seeds M K,fun v => {v},row M⟩

variable {M K : ℕ} {v : Tag} {u : ℤ}

theorem mem_tags : v ∈ tags M K ↔ |v.2| ≤ (M : ℤ) ∧ (K : ℤ) ≤ 1000*|v.2| := by
  rcases v with ⟨c,i⟩
  cases c <;> simp [tags,abs_le]

theorem tags_count (large : 1 ≤ M) (K : ℕ) : (tags M K).card ≤ 9*M := by
  refine (card_filter_le _ _).trans ?_
  have h : ({Col.x,Col.y,Col.z} : Finset Col).card = 3 := by decide
  rw [card_product,h,Int.card_Icc]
  omega

theorem seeds_count (M : ℕ) (v : Tag) (large : 2000 ≤ K) :
    K ≤ 200*(seeds M K v).card := by
  let small := Icc (-((K : ℤ)/1000)) ((K : ℤ)/1000)
  let a := small.image (fun i => i-left M v)
  let b := small.image (fun i => right M v-i)
  have sub : Icc (-((K : ℤ)/200)) ((K : ℤ)/200) ⊆ seeds M K v ∪ (a ∪ b) := by
    intro w hw
    rw [mem_union,mem_union]
    by_cases hw₁ : (K : ℤ) ≤ 1000*|(first M v w).2|
    · by_cases hw₂ : (K : ℤ) ≤ 1000*|(second M v w).2|
      · exact .inl (mem_filter.mpr ⟨hw,hw₁,hw₂⟩)
      · refine .inr (.inr (mem_image.mpr ⟨(second M v w).2,?_,?_⟩))
        · rw [abs_eq_max_neg] at hw₂
          exact mem_Icc.mpr (by omega)
        · simp only [second]
          omega
    · refine .inr (.inl (mem_image.mpr ⟨(first M v w).2,?_,?_⟩))
      · rw [abs_eq_max_neg] at hw₁
        exact mem_Icc.mpr (by omega)
      · simp only [first]
        omega
  have count := (card_le_card sub).trans (card_union_le _ _)
  have cap := (card_union_le a b).trans (Nat.add_le_add (show a.card ≤ small.card from
    card_image_le) (show b.card ≤ small.card from card_image_le))
  unfold small at cap
  rw [Int.card_Icc] at count
  rw [Int.card_Icc] at cap
  omega

theorem row_sum (M : ℕ) (v : Tag) (u : ℤ) :
    v.2 + (first M v u).2 + (second M v u).2 = 0 := by
  have := v.1.total M
  simp only [first,second,left,right,disp]
  omega

theorem row_width (M : ℕ) (v : Tag) (u : ℤ) : (row M v u).card ≤ 3 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ (card_singleton _).le)))

theorem in_extra {x : Tag} (h : x ∈ (system M K).extra v u) :
    x = first M v u ∨ x = second M v u := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp h
  simp only [system,row,mem_insert,mem_singleton] at h h'
  exact h.resolve_left h'

theorem hit (M K : ℕ) (v x : Tag) :
    load (seeds M K v) ((system M K).extra v) x ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have h₁ := in_extra (mem_filter.mp hi).2
  have h₂ := in_extra (mem_filter.mp hj).2
  have ne := v.1.ordered.2.2
  rcases h₁ with rfl | rfl <;> rcases h₂ with he | he <;>
    simp only [first,second,Prod.mk.injEq] at he
  · omega
  · exact False.elim (ne he.1)
  · exact False.elim (ne he.1.symm)
  · omega

#print axioms seeds_count
#print axioms hit

end Cut.Dict.Triangle
