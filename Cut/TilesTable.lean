import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-! Digit tables for the three-column matching. The first level has
seven blocks. In the second level each half-sum appears once with
each choice of the parity bit. -/

namespace Cut.Tiles

structure Row where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

def col (c : Fin 3) (a : Row) : ℤ :=
  match c.val with
  | 0 => a.x
  | 1 => a.y
  | _ => a.z

def Row.Balanced (a : Row) : Prop := a.x + a.y + a.z = 0

def base (b : Fin 7) : Row :=
  match b.val with
  | 0 => ⟨0,1,-1⟩
  | 1 => ⟨-2,0,2⟩
  | 2 => ⟨-3,3,0⟩
  | 3 => ⟨-1,-2,3⟩
  | 4 => ⟨1,2,-3⟩
  | 5 => ⟨2,-3,1⟩
  | _ => ⟨3,-1,-2⟩

theorem base_total : ∀ b, (base b).Balanced := by
  unfold Row.Balanced
  decide

theorem base_bounds : ∀ b c, -3 ≤ col c (base b) ∧ col c (base b) ≤ 3 := by decide

theorem base_sep : ∀ b b' c, col c (base b) = col c (base b') → b = b' := by decide

def pair (i : Fin 16) : ℤ × ℤ × Bool :=
  match i.val with
  | 0 => (0,0,false)
  | 1 => (-1,-1,false)
  | 2 => (-8,2,false)
  | 3 => (-6,-2,false)
  | 4 => (-4,-4,true)
  | 5 => (-2,6,false)
  | 6 => (4,-8,false)
  | 7 => (6,-6,true)
  | 8 => (2,4,false)
  | 9 => (7,-5,false)
  | 10 => (-7,1,true)
  | 11 => (-5,3,true)
  | 12 => (1,5,true)
  | 13 => (-3,7,true)
  | 14 => (3,-7,true)
  | _ => (5,-3,true)

def left (i : Fin 16) := (pair i).1
def right (i : Fin 16) := (pair i).2.1
def bit (i : Fin 16) := (pair i).2.2
def half (i : Fin 16) := (left i + right i) / 2

theorem pair_bounds : ∀ i, (-8 ≤ left i ∧ left i ≤ 7) ∧
    (-8 ≤ right i ∧ right i ≤ 7) ∧ (-4 ≤ half i ∧ half i ≤ 3) ∧
    left i + right i = 2*half i ∧ (half i = -4 → bit i = false → i = 3) := by
  decide

theorem left_sep : ∀ i j, left i = left j → i = j := by decide
theorem right_sep : ∀ i j, right i = right j → i = j := by decide
theorem half_sep : ∀ i j, half i = half j → bit i = bit j → i = j := by decide

open Finset

abbrev Tile := Fin 16 × ℕ

def high : Finset (Fin 16) := univ.filter (fun i => bit i)
def offset (r : ℕ) (i : Fin 16) := if bit i then r else 0

/-- At the lower end of digit pair 3 the third entry would be the
excluded endpoint 8h. Delete precisely one extra position. -/
def omitted (h r : ℕ) : Finset Tile :=
  insert (3,0) (high ×ˢ Ico (h-r) h)

def tiles (h r : ℕ) := (univ ×ˢ range h) \ omitted h r

theorem mem_tiles {h r : ℕ} {a : Tile} :
    a ∈ tiles h r ↔ a.2 + offset r a.1 < h ∧ ¬(a.1 = 3 ∧ a.2 = 0) := by
  rcases a with ⟨i,v⟩
  simp only [tiles,omitted,high,mem_sdiff,mem_product,mem_insert,mem_range,
    mem_filter,mem_univ,mem_Ico,true_and,Prod.mk.injEq,offset]
  cases bit i <;> simp
  omega

theorem tiles_count {h r : ℕ} (hr : r ≤ h) (hh : 0 < h) :
    (tiles h r).card + 8*r + 1 = 16*h := by
  have high_card : high.card = 8 := by decide
  have sub : omitted h r ⊆ univ ×ˢ range h := by
    intro a ha
    rw [omitted,mem_insert,mem_product,mem_Ico] at ha
    rw [mem_product,mem_range]
    refine ⟨mem_univ _,?_⟩
    rcases ha with rfl | ha
    · exact hh
    · exact ha.2.2
  have cut : ((3,0) : Tile) ∉ high ×ˢ Ico (h-r) h :=
    fun ha => (by decide : (3 : Fin 16) ∉ high) (mem_product.mp ha).1
  unfold tiles
  have e := card_le_card sub
  rw [card_sdiff_of_subset sub]
  simp only [card_product,card_univ,Fintype.card_fin,card_range,omitted,
    card_insert_of_notMem cut,high_card,Nat.card_Ico] at e ⊢
  omega

#print axioms tiles_count
#print axioms half_sep

end Cut.Tiles
