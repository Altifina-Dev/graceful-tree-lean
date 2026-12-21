import Cut.BoundaryBase
import Mathlib.Data.Fintype.Prod

/-!
The variable t is twice the integral depth of the new vertex below b₀.
A single entry has depth t plus a known offset. An internal edge of
a component uses the absolute difference of two variables.
-/

namespace Cut.BalanceDepth

open ScaleHigh Boundary List

inductive Row (V : Type*)
  | single (x : V) (input high : Bool) (shift : ℤ)
  | internal (x y : V)
  deriving DecidableEq

abbrev Lane := Bool × Bool

def parity (e : Bool) : ℤ := if e then 1 else 0

variable {V : Type*} {C : Type*}

namespace Row

def site (x : V) : Row V := .single x true true 0

def closed (x : V) (u : Slot) : Row V :=
  .single x false (!u.high) (if u.high then -u.depth else u.depth)

def mate (x : V) : Task → Row V
  | .lowIn j => .single x false true j
  | .highIn j => .single x false false (-j)
  | .lowOut j => .single x true true j

def first : Row V → V
  | .single x .. | .internal x _ => x

def lane : Row V → Lane
  | .single _ i _ d => (i,decide (d%2 = 1))
  | .internal .. => (false,false)

def entry (t : V → ℤ) : Row V → Slot
  | .single x _ h d => ⟨h,t x + d⟩
  | .internal x y => ⟨false,|t x - t y|⟩

theorem site_entry (x : V) (t : V → ℤ) : (site x).entry t = ⟨true,t x⟩ := by
  simp [site,entry]

theorem mate_entry (x : V) (u : Task) (t : V → ℤ) : (mate x u).entry t = u.mate (t x) := by
  cases u <;> simp [mate,entry,Task.mate,sub_eq_add_neg]

theorem mate_lane (x : V) (u : Task) :
    (mate x u).lane = (!u.isInput,decide (u.depth%2 = 1)) := by
  cases u <;> simp [lane,mate,Task.isInput,Task.depth]

theorem closed_lane (x : V) (u : Slot) (even : u.depth%2 = 0) :
    (closed x u).lane = (false,false) := by
  simp only [closed,lane]
  split <;> simp <;> omega

theorem entry_parity {t : V → ℤ} (even : ∀ x, t x % 2 = 0) (r : Row V) :
    (r.entry t).depth%2 = parity r.lane.2 := by
  cases r with
  | single x i h d =>
    have := even x
    simp only [lane,entry,parity,decide_eq_true_eq]
    split <;> omega
  | internal x y =>
    have := even x
    have := even y
    simp only [entry,lane,parity,abs_eq_max_neg]
    norm_num
    omega

end Row

/-- Edges point from the false class to the true class of a block.
Slots of previously placed neighbors are measured from a₀ or b₀. -/
structure Frame (V : Type*) (C : Type*) where
  block : V → C
  side : V → Bool
  old : V → Option Slot
  task : V → Option Task
  edges : List (V × V)

namespace Frame

variable (f : Frame V C)

def singles (x : V) : List (Row V) :=
  [Row.site x] ++ (f.old x).toList.map (Row.closed x) ++
    (f.task x).toList.map (Row.mate x)

variable [Fintype V]

noncomputable def rows : List (Row V) :=
  (Finset.univ : Finset V).toList.flatMap f.singles ++
    f.edges.map (fun p => Row.internal p.1 p.2)

noncomputable def demands (l : Lane) := f.rows.filter (fun r => r.lane == l)

noncomputable def used (t : V → ℤ) (l : Lane) := (f.demands l).map (Row.entry t)

structure Counts (h : ℕ) : Prop where
  equal : ∀ e, (f.demands (true,e)).length = (f.demands (false,e)).length
  small : ∀ e, (f.demands (true,e)).length ≤ 2*h

variable [DecidableEq C]

structure Good (S : ℤ) (L : ℕ) : Prop where
  bounded : ∀ c, (Finset.univ.filter (fun x => f.block x = c)).card ≤ L
  unique : f.edges.Nodup
  inside : ∀ x y, (x,y) ∈ f.edges →
    f.block x = f.block y ∧ f.side x = false ∧ f.side y = true
  known : ∀ x u, f.old x = some u → u.depth % 2 = 0 ∧ |u.depth| ≤ 2*R S
  valid : ∀ x u, f.task x = some u → u.Good S
  apart : ∀ x u, f.task x = some u → u.isInput = true → f.old x ≠ some u.endpoint

end Frame
end Cut.BalanceDepth
