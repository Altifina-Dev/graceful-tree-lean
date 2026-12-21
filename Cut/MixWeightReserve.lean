import Cut.MixWeightAccuracy
import Cut.MixRepairAssets
import Mathlib.Data.Fintype.Pi

/-! The reserve supplied to the window correction. A signed array
on the full box shares its one-coordinate and successive signed
difference marginals with a nonnegative measure on ordered rows.
The two row lists count occurrences, including repeated rows. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

open MixRepair

def arity (path : Bool) : ℕ := if path then 4 else 2
abbrev Pos (path : Bool) := Fin (arity path)
abbrev Tuple (path : Bool) := Pos path → ℤ

def box (path : Bool) (H : ℤ) : Finset (Tuple path) :=
  Fintype.piFinset (fun _ => ranks H)

theorem mem_box {path : Bool} {H : ℤ} {z : Tuple path} :
    z ∈ box path H ↔ ∀ i, z i ∈ ranks H := by
  simp [box]

def tuple (path : Bool) (u : Row) : Tuple path :=
  fun i => match i.val with
    | 0 => u.a
    | 1 => u.x
    | 2 => u.y
    | _ => u.b

structure Reserve (path : Bool) where
  ordinary : List Row
  packet : List Row
  θ : ℝ
  ψ : ℝ
  w : Tuple path → ℝ

namespace Reserve
variable {path : Bool} (D : Reserve path)

def rows (f : Row → ℝ) :=
  (D.θ + D.ψ) * (D.ordinary.map f).sum + D.θ * (D.packet.map f).sum

def weight (H : ℤ) (f : Tuple path → ℝ) :=
  ∑ z ∈ box path H, D.w z * f z

def total := D.rows (fun _ => 1)
def mark (a : ℤ) := D.rows (fun u => hit a u.a)

structure Valid (H : ℤ) (bound : ℝ) : Prop where
  pos : 0 ≤ D.θ
  extra : 0 ≤ D.ψ
  legal : ∀ u ∈ D.ordinary ++ D.packet, u.Valid path (H-1)
  gap : path → ∀ u ∈ D.ordinary ++ D.packet, u.b-u.a = MixRepair.gap (H-1)
  small : ∀ z ∈ box path H, |D.w z| ≤ bound
  position : ∀ (i : Pos path) (f : ℤ → ℝ),
    D.weight H (fun z => f (z i)) = D.rows (fun u => f (tuple path u i))
  step : ∀ (i j : Pos path), j.val = i.val+1 → ∀ f : ℤ → ℝ,
    D.weight H (fun z => f (z j-z i)) =
      D.rows (fun u => f (tuple path u j-tuple path u i))

def first (p : Bool) : Pos p := ⟨0, by cases p <;> decide⟩

theorem Valid.sum {H : ℤ} {b : ℝ} (h : D.Valid H b) :
    (∑ z ∈ box path H, D.w z) = D.total := by
  simpa only [weight,mul_one,total] using h.position (first path) (fun _ => 1)

theorem Valid.mark {H : ℤ} {b : ℝ} (h : D.Valid H b) (a : ℤ) :
    D.weight H (fun z => hit a (z (first path))) = D.mark a :=
  h.position (first path) (hit a)

end Reserve

end Cut.MixWeight
