import Cut.Band
import Mathlib.Algebra.Order.Ring.Abs

/-!
The allowed interval has radius m. A class indexed by an integer
modulo R uses a macro interval in the quotient and an offset of
absolute value at most 2R. The signs in band_fit are chosen so the
desired midpoint t/2 is positive.
-/

namespace Cut.Fibers

variable {m t w a u : ℤ}

def Large (m : ℤ) := 10^8*R ≤ m

theorem sizing (big : Large m) (hw : Width w) :
    0 ≤ size m w ∧
    999*m ≤ 1000*(R*w*size m w) ∧ R*w*size m w ≤ m := by
  obtain ⟨hl,hu⟩ := size_bounds (m:=m) hw
  obtain ⟨hw1,hw2⟩ := bounds hw
  rw [mul_add,mul_one] at hl
  rw [mul_add] at hu
  unfold Large R P Q at *
  have e : 999*m ≤ 1000*((16777215*16777217:ℤ)*w*size m w) ∧
      (16777215*16777217:ℤ)*w*size m w ≤ m := by omega
  refine ⟨?_,e⟩
  by_contra! h
  have neg := mul_neg_of_pos_of_neg (show 0 < (16777215*16777217:ℤ)*w by omega) h
  omega

theorem band_fit (big : Large m) (hw : Width w) (g : Good m t w)
    (off : |a| ≤ 2*R) (near : 1000000*|2*(R*u+a)-t| ≤ m) :
    size m w + 1 ≤ u ∧ u ≤ 3*size m w + 1 := by
  obtain ⟨_,hs,hs'⟩ := sizing big hw
  obtain ⟨hw1,hw2⟩ := bounds hw
  have pos : 0 < R*w := by unfold R P Q; omega
  have small := mul_le_mul_of_nonneg_left off (show 0 ≤ w by omega)
  have noise := mul_le_mul_of_nonneg_right hw2 (abs_nonneg (2*(R*u+a)-t))
  have ee : 1000000*|2*(R*w*u)+2*(w*a)-w*t| ≤ 1715*m := by
    rw [show 2*(R*w*u)+2*(w*a)-w*t = w*(2*(R*u+a)-t) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ w by omega)]
    omega
  have aa : |w*a| ≤ 2*(R*w) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ w by omega),show 2*(R*w)=w*(2*R) by ring]
    exact small
  have e : R*w*size m w < R*w*u ∧ R*w*u < R*w*(3*size m w) := by
    rw [show R*w*(3*size m w) = 3*(R*w*size m w) by ring]
    unfold Good at g
    rw [mul_assoc 10 w] at g
    unfold Large R P Q at *
    rw [abs_eq_max_neg] at aa ee
    omega
  have l := lt_of_mul_lt_mul_left e.1 pos.le
  have h := lt_of_mul_lt_mul_left e.2 pos.le
  omega

theorem shrinks (big : Large m) (hw : Width w) (g : Good m t w)
    (off : |a| ≤ 2*R) (bound : |u| ≤ 3*size m w + 1) :
    100 * |R*u+a| ≤ 99*t := by
  obtain ⟨_,_,hs⟩ := sizing big hw
  obtain ⟨hw1,hw2⟩ := bounds hw
  have pos : 0 < w := by omega
  have uu : |R*u+a| ≤ 3*R*size m w + 3*R := by
    have e := abs_add_le (R*u) a
    rw [abs_mul,abs_of_pos (show 0 < R by decide)] at e
    unfold R P Q at *
    omega
  apply le_of_mul_le_mul_left _ pos
  have ru := mul_le_mul_of_nonneg_left uu pos.le
  rw [show w*(3*R*size m w+3*R) = 3*(R*w*size m w)+3*R*w by ring] at ru
  rw [show w*(100*|R*u+a|) = 100*(w*|R*u+a|) by ring,
      show w*(99*t) = 99*(w*t) by ring]
  unfold Good at g
  rw [mul_assoc 10 w] at g
  unfold Large R P Q at *
  omega

end Cut.Fibers

#print axioms Cut.Fibers.band_fit
#print axioms Cut.Fibers.shrinks
