import Cut.ScaleHighSelect
import Cut.ScaleHighUnits
import Cut.ReverseBlock

/-!
A boundary request specifies a known entry on one of the two lists.
The interior entry on the opposite list depends on the chosen site.
All depths, including the site's depth t below the high reference,
use half-units. Input depths can be negative.
-/

namespace Cut.Boundary
open ScaleHigh Reverse

inductive Task
  | lowIn (j : ℤ)
  | highIn (j : ℤ)
  | lowOut (j : ℤ)
  deriving DecidableEq, Repr

namespace Task

def depth : Task → ℤ
  | lowIn j | highIn j | lowOut j => j

def isInput : Task → Bool
  | lowIn _ | highIn _ => true
  | lowOut _ => false

def endpoint : Task → Slot
  | lowIn j | lowOut j => ⟨false,j⟩
  | highIn j => ⟨true,j⟩

def mate (u : Task) (t : ℤ) : Slot := match u with
  | lowIn j | lowOut j => ⟨true,t+j⟩
  | highIn j => ⟨false,t-j⟩

def link (u : Task) (t : ℤ) : Link :=
  if u.isInput then ⟨u.endpoint,u.mate t⟩ else ⟨u.mate t,u.endpoint⟩

def Good (S : ℤ) (u : Task) : Prop :=
  (if u.isInput then -2*a0 S else 1) ≤ u.depth ∧ u.depth ≤ 2*R S

variable {S P t : ℤ} {u : Task}

theorem endpoint_depth (u : Task) : u.endpoint.depth = u.depth := by cases u <;> rfl

theorem mate_grid (u : Task) (even : t%2 = 0) : (u.mate t).depth%2 = u.depth%2 := by
  cases u <;> simp only [mate,depth] <;> omega

theorem Good.bound (h : Good S u) (a : Large S) : |u.depth| ≤ 2*R S := by
  have := a.room
  unfold Good at h
  rw [abs_le]
  split at h <;> omega

theorem Good.near (h : Good S u) (a : Large S) (t : ℤ) :
    |(u.mate t).depth-t| ≤ 2*R S := by
  have le := h.bound a
  cases u <;> simp only [mate,depth,abs_eq_max_neg] at le ⊢ <;> omega

theorem Good.interior (h : Good S u) (a : Large S) (lo : 4*R S < t) :
    2*R S < (u.mate t).depth := by
  have := abs_le.mp (h.near a t)
  omega

theorem Good.length (h : Good S u) (a : Large S) (lo : 4*R S < t)
    (hi : t+2*R S < 2*Q0 P S) :
    |(2*b0 P S-t) - (2*a0 S + (u.link t).input.label (2*Q0 P S))| =
      (u.link t).output.label (2*Q0 P S) := by
  have := a.room
  unfold Q0 at hi
  cases u <;> simp [Good,depth,link,isInput,endpoint,mate,Slot.label,b0,Q0,abs_eq_max_neg]
    at h ⊢ <;> omega

#print axioms Good.length
#print axioms Good.near

end Task
end Cut.Boundary
