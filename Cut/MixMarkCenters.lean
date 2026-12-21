import Cut.MixMarkClaim

/-!
The six windows of displacements are separated even after
the signs of lengths are forgotten. For leaves the anchor must
also be kept apart from the length column.
-/

namespace Cut.MixMark
open MixRepair Rotation Rotation.Point

variable {path : Bool} {M x y : ℤ} {i j : Edge}

structure Proper (path : Bool) (M : ℤ) (z : Asset) : Prop where
  allowed : z.Allowed path M
  labels : (z.labels path).Nodup

theorem central_proper (m : 10000 ≤ M) (hi : i ∈ edges path) (hx : 10000*|x| ≤ M) :
    Proper path M (decode path M i x) := by
  rw [abs_eq_max_neg] at hx
  cases path <;> simp [edges,three,six] at hi
  · rcases hi with rfl|rfl|rfl <;> constructor <;>
      simp [decode,Asset.Allowed,Asset.labels,signedCenter,centerA,centerX,
        abs_eq_max_neg] <;> omega
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;>
    simp [decode,Asset.Allowed,Asset.labels,signedCenter,centerA,centerX,centerB,centerY,
      abs_eq_max_neg] <;> omega

set_option maxHeartbeats 3000000 in
theorem central_inj (m : 10000 ≤ M) (hi : i ∈ edges path) (hj : j ∈ edges path)
    (hx : 10000*|x| ≤ M) (hy : 10000*|y| ≤ M) {a : Resource}
    (p : a ∈ claim path (decode path M i x)) (q : a ∈ claim path (decode path M j y)) :
    i = j ∧ x = y := by
  rw [abs_eq_max_neg] at hx hy
  cases path <;> simp [edges,three,six] at hi hj
  · rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> cases a <;>
      simp [claim,decode,signedCenter,centerA,centerX,abs_eq_max_neg] at p q ⊢ <;> omega
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases a <;> simp [claim,decode,signedCenter,centerA,centerX,centerB,centerY,
      abs_eq_max_neg] at p q ⊢ <;> omega

#print axioms central_proper
#print axioms central_inj

end Cut.MixMark
