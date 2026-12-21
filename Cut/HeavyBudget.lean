import Cut.HeavyCollect

/-!
Here Z bounds I divided by the order of the smaller tree, and
L bounds earlier payments per site. The restoration takes D = I.
All constants are fixed before the tree is chosen.
-/

namespace Cut.Heavy
open G57 Piles ScaleHigh Restore.Signed Hall Finset

def target (Z : ℕ) := 10000000 * (Z+2) + 1

def quotient : ℕ := 10^16

def copiesBound (Z : ℕ) := Z * (1200*10^32)

def threshold (Z L : ℕ) := 2*L + 32*quotient + 4 + 1000000 * copiesBound Z ^ 3

def firstBand (S : ℤ) := 12*(S/12000)+1

def spread (S : ℤ) := mu S/1000000+12

variable {S P : ℤ} {I Z L K C h u n k : ℕ}

theorem enough_target (pos : 1 ≤ u) (size : h ≤ u) (hi : I ≤ Z*h) :
    ceiling (u-h) I + 1 ≤ ((target Z * u : ℕ) : ℤ) := by
  have := hi.trans (Nat.mul_le_mul_left Z size)
  unfold ceiling target
  rw [add_mul,one_mul,mul_assoc,add_mul]
  omega

theorem upper_target (c : Chosen k S) (pos : 1 ≤ u) (kh : k ≤ h) (size : h ≤ u)
    (hi : I ≤ Z*h) (huge : need (target Z) ≤ C)
    (total : u + C*u ≤ n) (eq : P = ((n:ℤ)-1)/4) :
    2 * (ceiling (u-h) I + S) < 4*Q0 P S := by
  have cmp : 2*target Z + 100 ≤ C := by
    have : 1 ≤ target Z := by unfold target; omega
    unfold need stride at huge
    omega
  have := (Nat.mul_le_mul_right u cmp).trans (show C*u ≤ n from by omega)
  rw [add_mul,mul_assoc] at this
  have := enough_target pos size hi
  have := c.large.base
  have lower := c.lower
  unfold radix at lower
  unfold Q0
  omega

theorem repetitions (c : Chosen k S) (size : h ≤ 300*k) (hi : I ≤ Z*h) :
    repeats I (mu S).toNat ≤ copiesBound Z := by
  have bound : h ≤ 1200*10^32*(mu S).toNat := by
    have := c.mu_upper
    unfold radix at this
    norm_num at this ⊢
    omega
  have le : I ≤ copiesBound Z * (mu S).toNat := by
    rw [copiesBound,mul_assoc]
    exact hi.trans (Nat.mul_le_mul_left _ bound)
  have := c.large.mu_min
  apply Nat.le_of_lt_succ
  rw [repeats,Nat.div_lt_iff_lt_mul (by omega : 0 < (mu S).toNat),Nat.succ_mul]
  omega

theorem donor_threshold (c : Chosen k S) (size : h ≤ 300*k) (hi : I ≤ Z*h)
    (low : threshold Z L ≤ K) :
    2*L + 32*quotient + 4 + 1000000 * repeats I (mu S).toNat ^ 3 ≤ K := by
  exact le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (repetitions c size hi) 3))) low

theorem parameters (a : Large S) (low : (mu S).toNat ≤ I) :
    64 ≤ (mu S).toNat ∧ 4 * ((mu S).toNat : ℤ) ≤ S ∧
    2*S ≤ quotient * (4 * ((mu S).toNat : ℤ)) ∧
    ((mu S).toNat : ℤ) < firstBand S ∧ 0 ≤ spread S ∧
    8 * (firstBand S + spread S) < S ∧ firstBand S % 3 = 1 ∧
    16 * spread S < ((mu S).toNat : ℤ) / 3 ∧ 32 * spread S ≤ I := by
  have := a.mu_min
  unfold firstBand spread quotient
  norm_num
  unfold mu radix at *
  omega

theorem limits {d : ℤ} (h : Parameter S d) :
    firstBand S ≤ d ∧ d ≤ firstBand S + spread S ∧ d % 3 = 1 := by
  obtain ⟨r,l,u⟩ := h
  unfold firstBand spread
  omega

#print axioms upper_target
#print axioms donor_threshold
#print axioms parameters

end Cut.Heavy
