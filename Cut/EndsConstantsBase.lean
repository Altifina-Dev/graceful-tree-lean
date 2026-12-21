import Cut.HeavyStock
import Cut.BalanceDepthConstants
import Cut.BoundaryExterior

/-!
Numerical choices common to the site placement and the restoration.
The component bound L and the ratio H of the compressed order to μ
determine the strip width. Choose the site thresholds only afterwards.
-/

namespace Cut.Ends
open G57 Piles ScaleHigh BalanceDepth Finset

def L := (4*radix^2).toNat

def H : ℕ := 1200*10^32

def W (h : ℕ) := B L H*h

def Z := 8*B L H

def charge := 3*allowance.toNat + 6 + donorLimit L H

def K := 2 + Heavy.threshold Z charge

def roundingBound (l h : ℕ) :=
  20 + 10000 * (3 * ((capacity l+1)^12 * (bins h * capacity l)))

theorem rounding (l h : ℕ) : threshold l h = roundingBound l h := by
  simp [threshold,roundoff,overhead,Lane,Phase,roundingBound]

def siteMin := minSites.toNat + L * roundingBound L H

def C := (2 + siteMin)*(100*Root.Λ) + Heavy.need (Heavy.target Z)

theorem baseC : 2*(100*Root.Λ) ≤ C :=
  (Nat.mul_le_mul_right _ (Nat.le_add_right 2 siteMin)).trans (Nat.le_add_right _ _)

theorem baseK : 2 ≤ K := Nat.le_add_right _ _

theorem heavy : Heavy.need (Heavy.target Z) ≤ C := Nat.le_add_left _ _

variable {V : Type*} [Fintype V] {T : Rooting V} {w x : V}
    {A : Finset V} {χ : V → Bool} {t weight : V → ℕ} {u k h n : ℕ} {S P : ℤ}

theorem count (p : Small T w x A χ t weight C K u) : siteMin ≤ A.card := by
  have huge : siteMin*(100*Root.Λ) ≤ C :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left siteMin 2)).trans (Nat.le_add_right _ _)
  exact (p.toRich.count huge).trans (card_le_card (filter_subset _ _))

theorem large_sites (p : Small T w x A χ t weight C K u) : minSites ≤ (A.card : ℤ) :=
  Int.toNat_le.mp ((Nat.le_add_right _ _).trans (count p))

theorem late_threshold (p : Small T w x A χ t weight C K u) (chosen : Chosen A.card S) :
    threshold L H ≤ (mu S).toNat := by
  rw [rounding]
  have cmp : L * roundingBound L H ≤ A.card := (Nat.le_add_left _ _).trans (count p)
  have size : 4*radix^2 * (roundingBound L H : ℤ) ≤ A.card := by
    have eq : 4*radix^2 = (L : ℤ) := by
      exact (Int.toNat_of_nonneg (by unfold radix; norm_num)).symm
    rw [eq]
    exact_mod_cast cmp
  have := chosen.mu_at_least size
  omega

theorem order (chosen : Chosen k S) (lower : k ≤ h) (upper : h ≤ 300*k) :
    R S ≤ h ∧ (mu S).toNat ≤ h ∧ h ≤ H*(mu S).toNat := by
  have lo := chosen.lower
  have hi := chosen.mu_upper
  have := chosen.large.boundary
  have := chosen.large.big
  have μ : mu S ≤ S := by unfold mu radix; omega
  unfold radix at lo hi
  unfold H
  norm_num at hi ⊢
  omega

theorem width (h : ℕ) : h ≤ W h ∧ 8*W h = Z*h := by
  constructor
  · have one : 0 < B L H := by unfold B bins factor; positivity
    exact Nat.le_mul_of_pos_left h one
  · rw [W,Z,mul_assoc]

theorem price {h : ℕ} (size : h ≤ H*(mu S).toNat) (late : 20 ≤ (mu S).toNat) :
    Heavy.threshold Z (Boundary.limit S (W h)) ≤ K := by
  have bound := cost_bound (L := L) size late
  have le : Boundary.limit S (W h) ≤ charge := by
    unfold charge Boundary.limit W
    omega
  apply le_trans _ (Nat.le_add_left _ _)
  unfold Heavy.threshold
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _) _) _

#print axioms large_sites
#print axioms late_threshold
#print axioms price

end Cut.Ends
