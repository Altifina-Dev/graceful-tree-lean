import Cut.MacroProduct

/-!
Repeated multiplication by seven retains one specified row. Its entire
fiber in the final product has small companion coordinates.
-/

namespace Cut.Macro

variable {q D B : ℤ}

private theorem first (hq : q = 3 ∨ q = 5 ∨ q = 9 ∨ q = 15) :
    ∃ D y z, 1 ≤ D ∧ 2*D+1 = q ∧ Template D y z ∧ y 1 = -1 ∧ z 1 = 0 := by
  rcases hq with rfl | rfl | rfl | rfl
  · obtain ⟨y,z,h,a,b⟩ := base1
    exact ⟨1, y, z, by decide, by decide, h, a, b⟩
  · obtain ⟨y,z,h,a,b⟩ := base2
    exact ⟨2, y, z, by decide, by decide, h, a, b⟩
  · obtain ⟨y,z,h,a,b⟩ := base4
    exact ⟨4, y, z, by decide, by decide, h, a, b⟩
  · obtain ⟨y,z,h,a,b⟩ := base7
    exact ⟨7, y, z, by decide, by decide, h, a, b⟩

theorem prepared (hq : q = 3 ∨ q = 5 ∨ q = 9 ∨ q = 15) (k : ℕ) :
    ∃ D y z, 1 ≤ D ∧ 2*D+1 = q*7^k ∧ Template D y z ∧ y 1 = -1 ∧ z 1 = 0 := by
  induction k with
  | zero => simpa only [pow_zero,mul_one] using first hq
  | succ k ih =>
    obtain ⟨D,y,z,hd,eq,h,a,b⟩ := ih
    obtain ⟨u,v,g,c,d⟩ := base3
    have big : 0 ≤ D := by omega
    refine ⟨radius 3 D, _, _, by unfold radius; omega, ?_, g.product h big, ?_, ?_⟩
    · rw [radius_eq,eq,pow_succ]
      ring
    · have e := product_eq big u y 0 (show (1 : ℤ) ∈ Set.Icc (-D) D from ⟨by omega,hd⟩)
      simpa only [zero_mul,zero_add,c,a] using e
    · have e := product_eq big v z 0 (show (1 : ℤ) ∈ Set.Icc (-D) D from ⟨by omega,hd⟩)
      simpa only [zero_mul,zero_add,d,b] using e

theorem special (hq : q = 3 ∨ q = 5 ∨ q = 9 ∨ q = 15) (k : ℕ) :
    ∃ y z, Template ((q*7^k-1)/2) y z ∧ y 1 = -1 ∧ z 1 = 0 := by
  obtain ⟨D,y,z,_,eq,h,a,b⟩ := prepared hq k
  rw [show (q*7^k-1)/2 = D by omega]
  exact ⟨_,_,h,a,b⟩

theorem Template.band {y z u v : ℤ → ℤ} (h : Template D y z) (a : y 1 = -1) (b : z 1 = 0)
    (g : Template B u v) (hb : 0 ≤ B) :
    Template (radius D B) (Macro.product B y u) (Macro.product B z v) ∧
      ∀ x ∈ Set.Icc (B+1) (3*B+1), |Macro.product B y u x| ≤ 3*B+1 ∧ |Macro.product B z v x| ≤ B := by
  refine ⟨h.product g hb, ?_⟩
  rintro x ⟨hx,hx'⟩
  let j := x - (2*B+1)
  have hj : j ∈ Set.Icc (-B) B := ⟨by unfold j; omega, by unfold j; omega⟩
  obtain ⟨lo₁,hi₁⟩ := g.yBij.mapsTo hj
  obtain ⟨lo₂,hi₂⟩ := g.zBij.mapsTo hj
  rw [show x = 1*(2*B+1)+j by unfold j; omega,
    product_eq hb y u 1 hj, product_eq hb z v 1 hj, a, b, neg_one_mul, zero_mul,
    abs_eq_max_neg, abs_eq_max_neg]
  omega

/-- One complete matching works simultaneously throughout the positive band. -/
theorem positive (hq : q = 3 ∨ q = 5 ∨ q = 9 ∨ q = 15) (k : ℕ) (hb : 0 ≤ B) :
    ∃ y z, Template ((q*7^k*(2*B+1)-1)/2) y z ∧
      ∀ x ∈ Set.Icc (B+1) (3*B+1), |y x| ≤ 3*B+1 ∧ |z x| ≤ B := by
  obtain ⟨D,y,z,_,eq,h,a,b⟩ := prepared hq k
  have e := radius_eq D B
  rw [eq] at e
  rw [show (q*7^k*(2*B+1)-1)/2 = radius D B by omega]
  exact ⟨_, _, h.band a b (cycle hb) hb⟩

/-- Reflection of all three columns works throughout the negative band. -/
theorem negative (hq : q = 3 ∨ q = 5 ∨ q = 9 ∨ q = 15) (k : ℕ) (hb : 0 ≤ B) :
    ∃ y z, Template ((q*7^k*(2*B+1)-1)/2) y z ∧
      ∀ x ∈ Set.Icc (-(3*B+1)) (-(B+1)), |y x| ≤ 3*B+1 ∧ |z x| ≤ B := by
  obtain ⟨y,z,h,k⟩ := positive hq k hb
  refine ⟨_,_,h.reflect,?_⟩
  rintro x ⟨hx,hx'⟩
  simpa only [abs_neg] using k (-x) ⟨by omega,by omega⟩

#print axioms special
#print axioms positive
#print axioms negative

end Cut.Macro
