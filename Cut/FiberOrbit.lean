import Cut.Fibers
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

/-! The two moduli divide 2^48-1. Close the exceptional residues
under negative doubling before installing the central packets. Each
orbit has length at most 48. -/

namespace Cut.Fibers
open Finset

def orbit (d : ℤ) := ((range 48) ×ˢ (range 800)).image
  (fun p => ((-2:ℤ)^p.1 * (p.2:ℤ)) % d)

theorem orbit_card (d : ℤ) : (orbit d).card ≤ 40000 := by
  refine card_image_le.trans ?_
  rw [card_product,card_range,card_range]
  decide

theorem seed {d x : ℤ} (h : 0 ≤ x % d ∧ x % d < 800) : x % d ∈ orbit d := by
  refine mem_image.mpr ⟨(0,(x%d).toNat), mem_product.mpr ⟨by simp, ?_⟩,?_⟩
  · rw [mem_range]
    dsimp
    omega
  · simp [Int.toNat_of_nonneg h.1]

theorem seedH {x i : ℤ} (hi : Index i) (hx : Horiz i x) : x % P ∈ orbit P := by
  obtain ⟨p,hp,e⟩ := hx
  have h := limits x i p hi hp e
  apply seed
  omega

theorem seedV {x i : ℤ} (hi : Index i) (hx : Vert i x) : x % Q ∈ orbit Q := by
  apply seed
  rw [hx.1]
  unfold Index at hi
  omega

theorem forward {d x : ℤ} (hd : (-2:ℤ)^48 ≡ 1 [ZMOD d])
    (hx : x%d ∈ orbit d) : (-2*x)%d ∈ orbit d := by
  obtain ⟨⟨j,a⟩,hp,he⟩ := mem_image.mp hx
  obtain ⟨hj,ha⟩ := mem_product.mp hp
  have h : ((-2:ℤ)^(j+1) * a) ≡ -2*x [ZMOD d] := by
    rw [pow_succ',mul_assoc]
    exact Int.ModEq.mul_left _ he
  rw [mem_range] at hj
  change j < 48 at hj
  by_cases e : j+1 < 48
  · exact mem_image.mpr ⟨(j+1,a),mem_product.mpr ⟨mem_range.mpr e,ha⟩,h⟩
  · rw [show j+1 = 48 by omega] at h
    refine mem_image.mpr ⟨(0,a),mem_product.mpr ⟨by simp,ha⟩,?_⟩
    change ((-2:ℤ)^0 * a) ≡ -2*x [ZMOD d]
    rw [pow_zero]
    exact ((hd.symm).mul_right _).trans h

theorem invariant {d x : ℤ} (hd : (-2:ℤ)^48 ≡ 1 [ZMOD d]) :
    (-2*x)%d ∈ orbit d ↔ x%d ∈ orbit d := by
  refine ⟨fun h => ?_,forward hd⟩
  have allPow (n : ℕ) : ((-2:ℤ)^(n+1)*x)%d ∈ orbit d := by
    induction n with
    | zero => simpa only [pow_one] using h
    | succ n ih =>
      rw [pow_succ' _ (n+1), mul_assoc]
      exact forward hd ih
  have e := allPow 47
  have zz : ((-2:ℤ)^48*x)%d = x%d := by
    simpa only [one_mul] using (hd.mul_right x).eq
  rw [← zz]
  exact e

def Clear (x : ℤ) := x%P ∉ orbit P ∧ x%Q ∉ orbit Q

theorem stable (x : ℤ) : Clear (-2*x) ↔ Clear x := by
  have hp : (-2:ℤ)^48 ≡ 1 [ZMOD P] := by decide
  have hq : (-2:ℤ)^48 ≡ 1 [ZMOD Q] := by decide
  unfold Clear
  rw [invariant hp,invariant hq]

theorem translate (x u : ℤ) : Clear (x+R*u) ↔ Clear x := by
  unfold Clear
  rw [show (x+R*u)%P = x%P by unfold R P Q; omega,
      show (x+R*u)%Q = x%Q by unfold R P Q; omega]

end Cut.Fibers

#print axioms Cut.Fibers.stable
