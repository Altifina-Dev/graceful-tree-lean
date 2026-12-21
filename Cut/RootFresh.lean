import Cut.Fresh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Select a batch of labels by avoiding equalities between affine
functions. The excluded ratios reserve room for halving a label
repeatedly at vertices with one unpaired child.
-/

namespace Cut.Root

open Finset

def Λ : ℕ := 10^4 * 2^120
def factor : ℕ := 2^120
def modulus : ℕ := 2^64

def Apart (x y : ℕ) :=
  ∀ i j : ℕ, i ≤ 64 → j ≤ 64 → 2^i*x ≠ 2^j*y

namespace Apart

theorem symm {x y : ℕ} (h : Apart x y) : Apart y x :=
  fun i j hi hj => (h j i hj hi).symm

theorem ne {x y : ℕ} (h : Apart x y) : x ≠ y := by
  simpa using h 0 0 (by decide) (by decide)

end Apart

structure Fresh (used batch : List ℕ) : Prop where
  inside : batch.Pairwise Apart
  clear : ∀ x ∈ batch, ∀ y ∈ used, Apart x y

namespace Fresh

variable {xs ys zs : List ℕ}

theorem unique (h : Fresh xs ys) : ys.Nodup := h.inside.imp (fun a => a.ne)

theorem disjoint (h : Fresh xs ys) : ys.Disjoint xs :=
  List.disjoint_left.mpr fun _ hy hx => (h.clear _ hy _ hx).ne rfl

theorem restrict (h : Fresh xs ys) (e : zs ⊆ xs) : Fresh zs ys :=
  ⟨h.inside,fun x hx y hy => h.clear x hx y (e hy)⟩

theorem combine (h : Fresh xs ys) (e : Fresh (ys ++ xs) zs) : Fresh xs (zs ++ ys) := by
  refine ⟨List.pairwise_append.mpr ⟨e.inside,h.inside,?_⟩,?_⟩
  · exact fun _ hx _ hy => e.clear _ hx _ (List.mem_append_left _ hy)
  intro x hx y hy
  rcases List.mem_append.mp hx with hz | hz
  · exact e.clear x hz y (List.mem_append_right _ hy)
  · exact h.clear x hz y hy

end Fresh

abbrev Line := ℤ × ℤ

namespace Line

def eval (t : ℤ) (l : Line) := l.1+l.2*t
def scale (i : ℕ) (l : Line) : Line := (2^i*l.1,2^i*l.2)
def old (x : ℕ) : Line := (2*x,0)

def apart (x y : Line) := x ≠ y ∧ x ≠ scale 1 y ∧ scale 1 x ≠ y

def regular (x : Line) := 2 ≤ x.2.natAbs ∧ x.2.natAbs ≤ 6

theorem eval_scale (i : ℕ) (t : ℤ) (x : Line) :
    eval t (scale i x) = 2^i*eval t x := by unfold scale eval; ring

theorem scale_add (i j : ℕ) (x : Line) : scale (i+j) x = scale i (scale j x) := by
  simp [scale,pow_add,mul_assoc]

theorem scale_inj (i : ℕ) : Function.Injective (scale i) := by
  intro x y he
  have hp : (2:ℤ)^i ≠ 0 := by positivity
  simp [scale,hp] at he
  exact Prod.ext he.1 he.2

theorem scaled {x y : Line} (hx : regular x) (hy : regular y)
    (h : apart x y) (i j : ℕ) : scale i x ≠ scale j y := by
  have branch {x y : Line} (hx : regular x) (hy : regular y) (h : apart x y)
      (i k : ℕ) : scale i x ≠ scale (i+k) y := by
    rw [scale_add]
    intro he
    have eq := scale_inj i he
    by_cases hz : k = 0
    · subst k
      exact h.1 (by simpa [scale] using eq)
    by_cases ho : k = 1
    · subst k
      exact h.2.1 eq
    have ee := congrArg (fun z : Line => z.2.natAbs) eq
    simp [scale,Int.natAbs_mul,Int.natAbs_pow] at ee
    have low : 4 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k by omega)
    have := Nat.mul_le_mul low hy.1
    have := hx.2
    omega
  rcases Nat.le_total i j with le | le
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    exact branch hx hy h i k
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    exact (branch hy hx ⟨h.1.symm,h.2.2.symm,h.2.1.symm⟩ j k).symm

def nums (n : ℕ) (xs : List Line) : Finset Line :=
  ((range n) ×ˢ xs.toFinset).image (fun x => scale x.1 x.2)

theorem in_nums {xs : List Line} {x : Line} (hx : x ∈ xs) {i n : ℕ} (hi : i < n) :
    scale i x ∈ nums n xs := by
  have hx' : (i,x) ∈ (range n) ×ˢ xs.toFinset := by
    rw [mem_product]
    exact ⟨mem_range.mpr hi,List.mem_toFinset.mpr hx⟩
  exact mem_image_of_mem (fun z : ℕ × Line => scale z.1 z.2) hx'

theorem enlarge_size (n : ℕ) (xs : List Line) : (nums n xs).card ≤ n*xs.length := by
  apply card_image_le.trans
  rw [card_product,card_range]
  exact Nat.mul_le_mul_left _ (List.toFinset_card_le _)

#print axioms scaled

end Line

end Cut.Root
