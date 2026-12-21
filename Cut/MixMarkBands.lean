import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Cut.MixRepairPacket
import Cut.MixMarkClaim

/-!
For a fixed column the packet entries lie in disjoint bands.
The band determines the port column and the multiplier, and
the entry then determines the port offset.
-/

namespace Cut.MixMark
open MixRepair Rotation Rotation.Point List

variable {path : Bool} {K M : ℤ} {i j e r s : Edge}

def tag (u : Edge × Edge) := read u.2 base * read u.1 shift

theorem tags_nodup (path : Bool) :
    (((edges path).product (both (edges path))).map tag).Nodup := by
  cases path
  · exact Rotation.distinct.1
  exact Rotation.distinct.2

theorem tag_inj (hi : i ∈ edges path) (hj : j ∈ edges path)
    (hr : r ∈ both (edges path)) (hs : s ∈ both (edges path))
    (h : tag (i,r) = tag (j,s)) : i = j ∧ r = s :=
  Prod.mk.inj (inj_on_of_nodup_map (tags_nodup path) (mem_product.mpr ⟨hi,hr⟩)
    (mem_product.mpr ⟨hj,hs⟩) h)

theorem scalar (hr : r ∈ both (edges path)) :
    read r base ≠ 0 ∧ |read r base| ≤ 7 := by
  have t : (both (edges path)).all
      (fun z => decide (read z base ≠ 0 ∧ |read z base| ≤ 7)) = true := by
    cases path <;> decide
  exact of_decide_eq_true (all_eq_true.mp t _ hr)

theorem origin_bound (hi : i ∈ edges path) : |read i shift| ≤ 10000 := by
  have t : (edges path).all (fun z => decide (|read z shift| ≤ 10000)) = true := by
    cases path <;> decide
  exact of_decide_eq_true (all_eq_true.mp t _ hi)

theorem repeated (path : Bool) : (both (edges path)).Nodup := by cases path <;> decide

def permitted (path : Bool) (K : ℤ) (z : MixRepair.Port) :=
  z.1 ∈ edges path ∧ |z.2| ≤ 6*K

def cell (K : ℤ) (e : Edge) (z : MixRepair.Port) (r : Edge) :=
  (100*K*read z.1 shift + z.2) * read r base - 100*K*read e shift

variable {z w : MixRepair.Port}

theorem cell_unique (hk : 0 < K) (hz : permitted path K z) (hw : permitted path K w)
    (hr : r ∈ both (edges path)) (hs : s ∈ both (edges path))
    (eq : cell K e z r = cell K e w s) : z = w ∧ r = s := by
  have bound (z : MixRepair.Port) (r : Edge) (a : permitted path K z)
      (b : r ∈ both (edges path)) : |z.2*read r base| ≤ 42*K := by
    rw [abs_mul]
    exact (mul_le_mul a.2 (scalar b).2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have diff : 100*K*(tag (z.1,r)-tag (w.1,s)) = w.2*read s base-z.2*read r base := by
    unfold tag
    unfold cell at eq
    dsimp
    linear_combination eq
  have l := bound z r hz hr
  have h := bound w s hw hs
  have a : |tag (z.1,r)-tag (w.1,s)| < 1 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 100*K by omega)
    have b := congrArg (fun x : ℤ => |x|) diff
    dsimp at b
    rw [abs_mul,abs_of_pos (show 0 < 100*K by omega)] at b
    rw [b]
    exact ((abs_sub _ _).trans (add_le_add h l)).trans_lt (by omega)
  rw [abs_eq_max_neg] at a
  obtain ⟨same,rfl⟩ := tag_inj hz.1 hw.1 hr hs (by omega)
  rw [same,sub_self,mul_zero] at diff
  have b := mul_right_cancel₀ (scalar hr).1 (sub_eq_zero.mp diff.symm)
  exact ⟨Prod.ext same b.symm,rfl⟩

#print axioms cell_unique

end Cut.MixMark
