import Cut.Paths

/-!
Numerical estimates for direct steps. The small parameter r bounds
local rank errors and changes in the path count. The excess q over
twice the width is much larger than r and much smaller than the width.
The same separation gives room for both uses of interval matching.
-/

namespace Cut.Opening.Prepare
open List Exchange

structure Site where
  t : ℕ
  b : ℕ
  l : ℕ
  w : ℕ
  e : ℕ
  a : ℕ
  x : List ℕ
  y : List ℕ
  z : List ℕ
  marks : List ℕ

namespace Site
def u (i : Site) := i.t-i.l-2*i.e
def mergers (i j : Site) := i.l-j.l
def births (i j : Site) := j.l-i.l
def strip (i j : Site) (r q : ℕ) (x y z : List ℕ) : Strip :=
  ⟨i.t,i.w,q,i.mergers j,i.births j,4*r,8*r,q,x,y,z⟩
end Site

/-- Step size and local discrepancies. No rank or mark lists enter
these scalar inequalities. -/
structure Gap (B D N r q : ℕ) (i j : Site) : Prop where
  denom : 4 ≤ D
  large : N ≤ i.w
  width : 2*i.w ≤ i.t
  room : 40*i.b ≤ (B+1)*i.w
  pos : 1 ≤ r
  sparse : 100000*r ≤ q
  scale : 100000*(D*D)*q ≤ i.w
  low : i.w ≤ i.l+r
  high : i.l ≤ i.w+r
  merge : i.l ≤ j.l+r
  start : j.l ≤ i.l+r
  here : i.e ≤ r
  there : j.e ≤ r
  move : 20*i.a ≤ q
  count : j.b = i.b+2*i.w+q+i.mergers j
  nextLow : i.t+2*i.w+q+i.mergers j ≤ j.t+r
  nextHigh : j.t ≤ i.t+2*i.w+q+i.mergers j+r

namespace Gap
variable {B D N r q : ℕ} {i j : Site} (h : Gap B D N r q i j)

include h

theorem wide : 100000*q ≤ i.w := by
  have hd := h.denom
  have he : 1 ≤ D*D := Nat.mul_pos (by omega) (by omega)
  exact (Nat.mul_le_mul_right q (Nat.mul_le_mul_left 100000 he)).trans h.scale

theorem radius :
    300 ≤ Nat.sqrt (i.w*q) ∧ 54*r ≤ Nat.sqrt (i.w*q) ∧
    100*D*Nat.sqrt (i.w*q) ≤ i.w := by
  have hr := h.pos
  have hq := h.sparse
  have hw := h.wide
  have low : q ≤ Nat.sqrt (i.w*q) :=
    Nat.le_sqrt.mpr (Nat.mul_le_mul_right _ (by omega))
  refine ⟨by omega,by omega,?_⟩
  apply Nat.mul_self_le_mul_self_iff.mp
  have hc := Nat.mul_le_mul_left i.w h.scale
  have hs := Nat.mul_le_mul_left (10000*(D*D)) (Nat.sqrt_le (i.w*q))
  have hz : 0 ≤ i.w*(D*D)*q := Nat.zero_le _
  linarith only [hc,hs,hz]

theorem budget {m x y k a b : ℕ} (hm : m = 2*i.w+q)
    (hx : x = m+i.births j) (hy : y = m+i.mergers j) (hk : k = 2*j.l)
    (ha : a = i.a) (hb : a+b = 2*i.l) :
    20*(m+2*(a*q + b*(8*r) + (x+i.births j-k)*q +
      y*(8*r) + (m+2*i.mergers j)*(8*r) + 5*(i.mergers j*m))) ≤ i.w*q := by
  have hw := h.wide
  have hl := h.low
  have hh := h.high
  have hr := h.pos
  have hq := h.sparse
  have ht := h.move
  have hc := h.merge
  have hd := h.start
  unfold Site.births Site.mergers at *
  have h₁ := Nat.mul_le_mul_right q (show a ≤ q by omega)
  have h₂ := Nat.mul_le_mul_right (8*r) (show b ≤ 3*i.w by omega)
  have h₃ := Nat.mul_le_mul_right q (show x+(j.l-i.l)-k ≤ 2*q by omega)
  have h₄ := Nat.mul_le_mul_right (8*r) (show y ≤ 3*i.w by omega)
  have h₅ := Nat.mul_le_mul_right (8*r) (show m+2*(i.l-j.l) ≤ 3*i.w by omega)
  have h₆ := Nat.mul_le_mul (show i.l-j.l ≤ r by omega) (show m ≤ 3*i.w by omega)
  have h₇ := Nat.mul_le_mul_left i.w hq
  have h₈ := Nat.mul_le_mul_right q hw
  have h₉ := Nat.mul_le_mul_left i.w hr
  have h₁₀ : m ≤ 3*i.w := by omega
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,Nat.zero_le (i.w*q)]

theorem spare :
    4*i.b + (B+1)*(4*i.mergers j+2*(8*r)) ≤ (B+1)*(2*(i.w/10)+1) := by
  have hw := h.wide
  have hr := h.pos
  have hq := h.sparse
  have hc := h.merge
  have hm := h.room
  have he : i.w + 10*(4*i.mergers j+2*(8*r)) ≤ 10*(2*(i.w/10)+1) := by
    unfold Site.mergers
    omega
  have hs := Nat.mul_le_mul_left (B+1) he
  linarith only [hm,hs]

theorem density (x y z : List ℕ) (hx : x.length = 2*i.w+q+i.births j) :
    let p := i.strip j r q x y z
    2*p.N+1+(x.length-2*j.l) ≤ p.m+p.N/D ∧
      2*(p.N/D)+(x.length-2*j.l) ≤ p.N+1 := by
  intro p
  have hw := h.wide
  have hq := h.sparse
  have hr := h.pos
  have hd := h.denom
  have hl := h.low
  have hm := h.merge
  have hb := h.start
  have one : i.mergers j ≤ r := by unfold Site.mergers; omega
  have two : x.length-2*j.l ≤ 2*q := by unfold Site.births at hx; omega
  have ne : p.N = i.w+2*q+2*i.mergers j+q+7*Nat.sqrt (i.w*q) := rfl
  have me : p.m = 2*i.w+q := rfl
  have hsq := h.radius
  have low : 100*q*D ≤ i.w := by
    have := Nat.mul_le_mul_right q (Nat.mul_le_mul_left D (show 1 ≤ D by omega))
    linarith only [this,h.scale,Nat.zero_le (D*q)]
  have he : 10*q+14*Nat.sqrt (i.w*q) ≤ p.N/D := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr
    have := hsq.2.2
    have : i.w ≤ p.N := by omega
    linarith only [low,hsq.2.2,this,Nat.zero_le i.w]
  have hu : 4*(p.N/D) ≤ p.N := (Nat.mul_le_mul_right (p.N/D) hd).trans (Nat.mul_div_le _ _)
  omega

#print axioms radius
#print axioms budget
#print axioms density

end Gap
end Cut.Opening.Prepare
