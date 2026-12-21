import Mathlib.Data.Fintype.BigOperators
import Cut.MixWeightReserve
import Cut.SpreadWeights

/-!
For position i we hold its shift at zero. For the difference
from i to j we copy the shift at j into i. In either case all
other coordinates can move independently, in one common direction.
-/

namespace Cut.MixDiffuse
open Finset MixWeight Spread
open scoped Classical
noncomputable section

variable {path : Bool} (i j : Pos path) (K : ℕ) (up : Bool)

def form : Tuple path →+ ℤ where
  toFun z := if i = j then z i else z j-z i
  map_zero' := by simp
  map_add' x y := by simp; split <;> ring

def side (up : Bool) (K : ℕ) :=
  if up then Icc (0 : ℤ) K else Icc (-(K : ℤ)) 0

def seed (i t : Pos path) (K : ℕ) (up : Bool) :=
  if t = i then ({0} : Finset ℤ) else side up K

def seeds := Fintype.piFinset (fun t => seed i t K up)

def copy (z : Tuple path) : Tuple path := fun t => if t = i then z j else z t

def shifts := (seeds i K up).image (copy i j)

theorem at_pivot {z : Tuple path} (h : z ∈ seeds i K up) : z i = 0 := by
  simpa [seed] using Fintype.mem_piFinset.mp h i

theorem in_side {z : Tuple path} (h : z ∈ seeds i K up) (t : Pos path) : z t ∈ side up K := by
  have a := Fintype.mem_piFinset.mp h t
  by_cases e : t = i
  · rw [e,at_pivot i K up h]
    cases up <;> simp [side]
  simpa [seed,e] using a

theorem seed_count : (seeds i K up).card = (K+1)^(arity path-1) := by
  have sz : (side up K).card = K+1 := by cases up <;> simp [side,Int.card_Icc]; omega
  rw [seeds,Fintype.card_piFinset,← prod_erase_mul _ _ (mem_univ i)]
  have e : ∏ t ∈ univ.erase i, (seed i t K up).card = ∏ _t ∈ univ.erase i, (K+1) := by
    exact prod_congr rfl fun t ht => by simp [seed,(mem_erase.mp ht).1,sz]
  rw [e,prod_const,card_erase_of_mem (mem_univ i),card_univ]
  simp [seed,Pos]

theorem shift_count : (shifts i j K up).card = (K+1)^(arity path-1) := by
  refine (card_image_of_injOn ?_).trans (seed_count i K up)
  intro x hx y hy e
  funext t
  by_cases a : t = i
  · rw [a,at_pivot i K up hx,at_pivot i K up hy]
  simpa [copy,a] using congrFun e t

def rule : Rule (Tuple path) where
  form := form i j
  shifts := shifts i j K up
  has := card_pos.mp (by rw [shift_count]; positivity)
  ker u hu := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    by_cases h : i = j
    · subst j
      simp [form,copy,at_pivot i K up hx]
    simp [form,copy,h]

theorem moves (z : Tuple path) (h : z ∈ (rule i j K up).shifts) (t : Pos path) :
    z t ∈ side up K := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  unfold copy
  split <;> exact in_side i K up hx _

#print axioms shift_count
#print axioms moves

end
end Cut.MixDiffuse
