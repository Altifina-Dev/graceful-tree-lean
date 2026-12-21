import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Perfect matchings of three centered integer intervals. A row is indexed by
its first coordinate. The last two columns permute the same interval.
-/

namespace Cut.Macro
open Finset

structure Template (D : ℤ) (y z : ℤ → ℤ) : Prop where
  yBij : Set.BijOn y (Set.Icc (-D) D) (Set.Icc (-D) D)
  zBij : Set.BijOn z (Set.Icc (-D) D) (Set.Icc (-D) D)
  sum : ∀ x ∈ Set.Icc (-D) D, x + y x + z x = 0

variable {B D : ℤ} {y z : ℤ → ℤ}

private theorem perm {f : ℤ → ℤ} (h : (Icc (-D) D).image f = Icc (-D) D) :
    Set.BijOn f (Set.Icc (-D) D) (Set.Icc (-D) D) := by
  have p := (card_image_iff.mp (congrArg Finset.card h)).bijOn_image
  rwa [← coe_image, h, coe_Icc] at p

private theorem complete (y : ℤ → ℤ) (hy : (Icc (-D) D).image y = Icc (-D) D)
    (hz : (Icc (-D) D).image (fun x => -x - y x) = Icc (-D) D) :
    Template D y (fun x => -x - y x) :=
  ⟨perm hy, perm hz, fun x _ => by omega⟩

private def lookup (D : ℤ) (l : List ℤ) (x : ℤ) := l.getD (x + D).toNat 0

private def Y1 := lookup 1 [0,1,-1]

theorem base1 : ∃ y z, Template 1 y z ∧ y 1 = -1 ∧ z 1 = 0 :=
  ⟨Y1, fun x => -x - Y1 x, complete Y1 (by decide) (by decide), by decide, by decide⟩

private def Y2 := lookup 2 [1,2,-2,-1,0]

theorem base2 : ∃ y z, Template 2 y z ∧ y 1 = -1 ∧ z 1 = 0 :=
  ⟨Y2, fun x => -x - Y2 x, complete Y2 (by decide) (by decide), by decide, by decide⟩

private def Y3 := lookup 3 [1,-1,3,0,2,-3,-2]

theorem base3 : ∃ y z, Template 3 y z ∧ y 0 = 0 ∧ z 0 = 0 :=
  ⟨Y3, fun x => -x - Y3 x, complete Y3 (by decide) (by decide), by decide, by decide⟩

private def Y4 := lookup 4 [2,0,-2,3,4,-1,1,-4,-3]

theorem base4 : ∃ y z, Template 4 y z ∧ y 1 = -1 ∧ z 1 = 0 :=
  ⟨Y4, fun x => -x - Y4 x, complete Y4 (by decide) (by decide), by decide, by decide⟩

private def Y7 := lookup 7 [2,0,-2,1,5,6,7,-4,-1,3,4,-5,-7,-3,-6]

theorem base7 : ∃ y z, Template 7 y z ∧ y 1 = -1 ∧ z 1 = 0 :=
  ⟨Y7, fun x => -x - Y7 x, complete Y7 (by decide) (by decide), by decide, by decide⟩

theorem perm_of_inj {f : ℤ → ℤ} (hf : Set.MapsTo f (Set.Icc (-D) D) (Set.Icc (-D) D))
    (inj : Set.InjOn f (Set.Icc (-D) D)) :
    Set.BijOn f (Set.Icc (-D) D) (Set.Icc (-D) D) := by
  rw [← coe_Icc] at hf inj ⊢
  exact ⟨hf, inj, surjOn_of_injOn_of_card_le f hf inj le_rfl⟩

def cyclic (B x : ℤ) := if x ≤ 0 then x + B else x - B - 1

theorem cycle (h : 0 ≤ B) :
    Template B (cyclic B) (fun x => -x - cyclic B x) := by
  refine ⟨perm_of_inj ?_ ?_, perm_of_inj ?_ ?_, fun _ _ => by omega⟩
  · rintro x ⟨hx, hx'⟩
    rw [Set.mem_Icc,cyclic]
    split <;> omega
  · rintro x ⟨hx, hx'⟩ u ⟨hu,hu'⟩ eq
    unfold cyclic at eq
    split_ifs at eq <;> omega
  · rintro x ⟨hx, hx'⟩
    rw [Set.mem_Icc]
    dsimp only [cyclic]
    split <;> omega
  · rintro x ⟨hx, hx'⟩ u ⟨hu,hu'⟩ eq
    dsimp only [cyclic] at eq
    split_ifs at eq <;> omega

private theorem negBij (D : ℤ) :
    Set.BijOn (fun x => -x) (Set.Icc (-D) D) (Set.Icc (-D) D) := by
  apply perm_of_inj
  · rintro x ⟨hl,hh⟩
    change -x ∈ Set.Icc (-D) D
    exact ⟨by omega,by omega⟩
  · intro x _ y _ eq
    change -x = -y at eq
    omega

theorem Template.reflect (t : Template D y z) :
    Template D (fun x => -y (-x)) (fun x => -z (-x)) :=
  ⟨(negBij D).comp (t.yBij.comp (negBij D)), (negBij D).comp (t.zBij.comp (negBij D)),
   fun x hx => by have := t.sum (-x) ((negBij D).mapsTo hx); omega⟩

#print axioms base7
#print axioms cycle
#print axioms Template.reflect

end Cut.Macro
