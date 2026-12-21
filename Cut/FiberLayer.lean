import Cut.FiberPairs
import Cut.MacroBand

/-!
Each prepared class is filled by one fixed matching. Placing the
origin at the centre of a band consumes at most a constant number
of positions at either end of the class. The same matching controls
every trial for every magnitude assigned to that band.
-/

namespace Cut.Fibers

variable {m t w a u : ℤ}

def rad (m w : ℤ) := (w*(2*size m w+1)-1)/2

theorem limits_rad (big : Large m) (hw : Width w) :
    3*size m w + 1 ≤ rad m w ∧
    R*(rad m w+2) ≤ m ∧ m ≤ R*(rad m w+3432) := by
  obtain ⟨hl,hu⟩ := size_bounds (m:=m) hw
  obtain ⟨h1,h2⟩ := bounds hw
  have b := (sizing big hw).1
  have c := mul_le_mul_of_nonneg_right h1 b
  rw [mul_add,mul_one,mul_assoc R w] at hl
  rw [mul_add,mul_assoc R w] at hu
  unfold rad
  rw [mul_add w,mul_one, show w*(2*size m w)=2*(w*size m w) by ring]
  unfold R P Q at *
  omega

theorem inside (big : Large m) (hw : Width w) (ha : |a| ≤ 2*R) :
    (|u| ≤ rad m w → |R*u+a| ≤ m) ∧
    (|R*u+a| ≤ m-3434*R → |u| ≤ rad m w) := by
  obtain ⟨_,h,k⟩ := limits_rad big hw
  unfold R P Q at *
  simp only [abs_eq_max_neg] at ha ⊢
  omega

def responds (m w : ℤ) (y z : ℤ → ℤ) : Prop :=
  ∀ t a b d u : ℤ, Good m t w → |a| ≤ 2*R → |b| ≤ 2*R → |d| ≤ 2*R →
    1000000*|2*(R*u+a)-t| ≤ m →
      |u| ≤ rad m w ∧ 100*|R*y u + b| ≤ 99*t ∧ 100*|R*z u + d| ≤ 99*t

theorem prepared (big : Large m) (hw : Width w) :
    ∃ y z, Macro.Template (rad m w) y z ∧ responds m w y z := by
  have hb := (sizing big hw).1
  obtain ⟨q,k,hq,eq⟩ := factors hw
  obtain ⟨y,z,g,sp⟩ := Macro.positive hq k hb
  rw [← eq] at g
  refine ⟨y,z,g,?_⟩
  intro t a b d u good ha hB hd near
  obtain ⟨lo,hi⟩ := band_fit big hw good ha near
  have le := (limits_rad big hw).1
  obtain ⟨l,r⟩ := sp u ⟨lo,hi⟩
  refine ⟨by rw [abs_eq_max_neg]; omega,shrinks big hw good hB l,?_⟩
  exact shrinks big hw good hd (by omega)

theorem mirrored (big : Large m) (hw : Width w) :
    ∃ y z, Macro.Template (rad m w) y z ∧
      ∀ t a b d u : ℤ, Good m t w → |a| ≤ 2*R → |b| ≤ 2*R → |d| ≤ 2*R →
        1000000*|2*(R*u+a)+t| ≤ m →
        |u| ≤ rad m w ∧ 100*|R*y u + b| ≤ 99*t ∧ 100*|R*z u + d| ≤ 99*t := by
  obtain ⟨y,z,g,sp⟩ := prepared big hw
  refine ⟨_,_,g.reflect,?_⟩
  intro t a b d u good ha hB hd near
  have e : 1000000*|2*(R*(-u)+ -a)-t| ≤ m := by
    rw [show 2*(R*(-u)+ -a)-t = -(2*(R*u+a)+t) by ring, abs_neg]
    exact near
  have k := sp t (-a) (-b) (-d) (-u) good (by rwa [abs_neg]) (by rwa [abs_neg])
    (by rwa [abs_neg]) e
  rw [show R*(-y (-u))+b = -(R*y (-u)+ -b) by ring,
      show R*(-z (-u))+d = -(R*z (-u)+ -d) by ring,abs_neg,abs_neg]
  simpa only [abs_neg] using k

end Cut.Fibers

#print axioms Cut.Fibers.inside
#print axioms Cut.Fibers.prepared
#print axioms Cut.Fibers.mirrored
