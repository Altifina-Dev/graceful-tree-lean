import Cut.MixGroupObject
import Cut.MixGroupBorder

/-!
For a site at local label c, a paired request has label y and
length y-c. The menus need only the pairs with numbers in one
common block. With the border labels excluded this holds for
all contacts at listed sites.
-/

namespace Cut.MixSelect
open MixMark MixRepair MixMenu Finset
open scoped Classical
noncomputable section

variable {S : Type*} [Fintype S] {M W : ℕ} {u : S → ℤ}

def pairs (M W : ℕ) (u : S → ℤ) := ((univ : Finset S) ×ˢ Icc (1:ℤ) M).filter
  (fun t => 1 ≤ t.2-u t.1 ∧ t.2-u t.1 ≤ M ∧ t.2/W = (t.2-u t.1)/W)

abbrev Group (M W : ℕ) (u : S → ℤ) := ↥(pairs M W u)

theorem mem_pairs {s : S} {y : ℤ} :
    (s,y) ∈ pairs M W u ↔
      (1 ≤ y ∧ y ≤ M) ∧ 1 ≤ y-u s ∧ y-u s ≤ M ∧ y/W = (y-u s)/W := by
  simp [pairs]

theorem same_pair {s : S} {y : ℤ} {k : ℕ}
    (pos : 0 < W) (lo : 0 ≤ u s) (hi : u s ≤ k)
    (low : u s < y) (le : y ≤ M) (out : y ∉ border M W k) :
    (s,y) ∈ pairs M W u :=
  mem_pairs.mpr ⟨⟨by omega,le⟩,by omega,by omega,same_block pos lo hi (by omega) le out⟩

namespace Group

def y (g : Group M W u) := g.val.2
def s (g : Group M W u) := g.val.1
def d (g : Group M W u) := g.y - u g.s

theorem labels (g : Group M W u) : 1 ≤ g.y ∧ g.y ≤ M := (mem_pairs.mp g.property).1

theorem lengths (g : Group M W u) : 1 ≤ g.d ∧ g.d ≤ M :=
  ⟨(mem_pairs.mp g.property).2.1,(mem_pairs.mp g.property).2.2.1⟩

variable (path : Bool) (C : Type*)

def low (g : Group M W u) : Object C path M := .inr (number path M (.label g.y))

def high (g : Group M W u) : Object C path M := .inr (number path M (.length g.d))

@[simp] theorem label_val (g : Group M W u) :
    (number path M (.label g.y)).val = .label g.y :=
  value_number (mem_numbers.mpr ⟨_,(by have := g.labels; omega),g.labels.2,.inl rfl⟩)

@[simp] theorem fee_val (g : Group M W u) :
    (number path M (.length g.d)).val = .length g.d :=
  value_number (mem_numbers.mpr ⟨_,(by have := g.lengths; omega),g.lengths.2,.inr (.inl rfl)⟩)

@[simp] theorem label_read (g : Group M W u) : reading (g.low path C) = g.y := by
  simp [reading,low,assetValue]

@[simp] theorem fee_read (g : Group M W u) : reading (g.high path C) = g.d := by
  simp [reading,high,assetValue]

def grid (M : ℕ) (u : S → ℤ) (w : 0 < W) : Grid (Object C path M) (Group M W u) S M W where
  pos := w
  site g := g.s
  offset := u
  label := low path C
  fee := high path C
  value := reading
  split g h := by
    intro e
    have := congrArg Subtype.val (Sum.inr.inj e)
    simp at this
  left g := by rw [label_read]; exact g.labels
  step g := by rw [label_read,fee_read,d]; omega
  simple g h a b := by
    rw [label_read,label_read] at b
    exact Subtype.ext (Prod.ext a b)
  same g := by
    rw [label_read,fee_read]
    exact (mem_pairs.mp g.property).2.2.2

#print axioms grid

end Group
end
end Cut.MixSelect
