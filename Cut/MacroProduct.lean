import Cut.Macro
import Mathlib.Tactic.Ring

/-!
Each coordinate has unique high and low digits in the two centered intervals.
Multiplication by the size of the low interval carries the high digit.
-/

namespace Cut.Macro

def radius (D B : ℤ) := D * (2*B+1) + B
def high (B x : ℤ) := (x+B)/(2*B+1)
def low (B x : ℤ) := x - high B x * (2*B+1)
def product (B : ℤ) (f g : ℤ → ℤ) (x : ℤ) :=
  f (high B x) * (2*B+1) + g (low B x)

variable {D B x i j : ℤ} {y z u v : ℤ → ℤ}

private theorem lower (hb : 0 ≤ B) (x : ℤ) : low B x ∈ Set.Icc (-B) B := by
  have pos : 0 < 2*B+1 := by omega
  have lo := Int.emod_nonneg (x+B) pos.ne'
  have hi := Int.emod_lt_of_pos (x+B) pos
  have eq := Int.mul_ediv_add_emod (x+B) (2*B+1)
  unfold low high
  rw [mul_comm _ (2*B+1), Set.mem_Icc]
  omega

private theorem upper (hb : 0 ≤ B) (hx : x ∈ Set.Icc (-(radius D B)) (radius D B)) :
    high B x ∈ Set.Icc (-D) D := by
  have pos : 0 < 2*B+1 := by omega
  rw [Set.mem_Icc] at hx
  unfold radius at hx
  constructor
  · rw [high,Int.le_ediv_iff_mul_le pos,neg_mul]
    omega
  · have h : x+B < (D+1)*(2*B+1) := by rw [add_mul,one_mul]; omega
    exact Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul pos h)

theorem digits (hb : 0 ≤ B) (i : ℤ) (hj : j ∈ Set.Icc (-B) B) :
    high B (i * (2*B+1) + j) = i ∧ low B (i * (2*B+1) + j) = j := by
  have ne : 2*B+1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide : (0 : ℤ) ≤ 2) hb)
      (by decide : (0 : ℤ) < 1)).ne'
  rw [Set.mem_Icc] at hj
  have h : high B (i * (2*B+1) + j) = i := by
    rw [high, add_assoc, add_comm, Int.add_mul_ediv_right _ _ ne,
      Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  exact ⟨h, by rw [low,h]; omega⟩

theorem product_eq (hb : 0 ≤ B) (f g : ℤ → ℤ) (i : ℤ) (hj : j ∈ Set.Icc (-B) B) :
    product B f g (i * (2*B+1) + j) = f i * (2*B+1) + g j := by
  rw [product,(digits hb i hj).1,(digits hb i hj).2]

theorem product_bij (hb : 0 ≤ B)
    (f : Set.BijOn y (Set.Icc (-D) D) (Set.Icc (-D) D))
    (g : Set.BijOn u (Set.Icc (-B) B) (Set.Icc (-B) B)) :
    Set.BijOn (product B y u) (Set.Icc (-(radius D B)) (radius D B))
      (Set.Icc (-(radius D B)) (radius D B)) := by
  apply perm_of_inj
  · intro x hx
    obtain ⟨l,r⟩ := f.mapsTo (upper hb hx)
    have h₁ := Int.mul_le_mul_of_nonneg_right l (show 0 ≤ 2*B+1 by omega)
    have h₂ := Int.mul_le_mul_of_nonneg_right r (show 0 ≤ 2*B+1 by omega)
    rw [neg_mul] at h₁
    obtain ⟨h₃,h₄⟩ := g.mapsTo (lower hb x)
    unfold product radius
    rw [Set.mem_Icc]
    omega
  · intro x hx x' hx' eq
    have d := digits hb (y (high B x)) (g.mapsTo (lower hb x))
    have d' := digits hb (y (high B x')) (g.mapsTo (lower hb x'))
    have e₁ := d.1.symm.trans ((congrArg (high B) eq).trans d'.1)
    have e₂ := d.2.symm.trans ((congrArg (low B) eq).trans d'.2)
    have hi := f.injOn (upper hb hx) (upper hb hx') e₁
    have lo := g.injOn (lower hb x) (lower hb x') e₂
    unfold low at lo
    rw [hi] at lo
    omega

theorem Template.product (f : Template D y z) (g : Template B u v) (hb : 0 ≤ B) :
    Template (radius D B) (Macro.product B y u) (Macro.product B z v) := by
  refine ⟨product_bij hb f.yBij g.yBij, product_bij hb f.zBij g.zBij, ?_⟩
  intro x hx
  have hi := f.sum _ (upper hb hx)
  have lo := g.sum _ (lower hb x)
  have eq : x = high B x * (2*B+1) + low B x := by unfold low; omega
  unfold Macro.product
  calc
    _ = (high B x + y (high B x) + z (high B x)) * (2*B+1) +
        (low B x + u (low B x) + v (low B x)) := by
      conv => lhs; lhs; lhs; rw [eq]
      ring
    _ = 0 := by rw [hi,lo,zero_mul,zero_add]

theorem radius_eq (D B : ℤ) : 2 * radius D B + 1 = (2*D+1)*(2*B+1) := by
  unfold radius
  ring

#print axioms Template.product

end Cut.Macro
