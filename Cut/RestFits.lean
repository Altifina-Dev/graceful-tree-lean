import Cut.RestState

/-!
Variation of the strip bounds when a few endpoints are resting.
The same number of active marks is lost at each end of the strip.
The balance is unchanged. The cost uses the larger allowance for
entries outside the main interval.
-/

namespace Cut.Opening.Prepare.Rest
open List

variable {B D N r q : ℕ} {i j : Site} (h : Gap B D N r q i j)

include h

theorem budget {m x y k a b : ℕ} (hm : m = 2*i.w+q)
    (hx : x = m+i.births j) (hy : y = m+i.mergers j) (hk : 2*j.l ≤ k+r)
    (ha : a ≤ i.a) (hb : a+b ≤ 2*i.l) :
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

theorem density {k : ℕ} (hk : 2*j.l ≤ k+r) (x y z : List ℕ) (hx : x.length = 2*i.w+q+i.births j) :
    let p := i.strip j r q x y z
    2*p.N+1+(x.length-k) ≤ p.m+p.N/D ∧
      2*(p.N/D)+(x.length-k) ≤ p.N+1 := by
  intro p
  have hw := h.wide
  have hq := h.sparse
  have hr := h.pos
  have hd := h.denom
  have hl := h.low
  have hm := h.merge
  have hb := h.start
  have one : i.mergers j ≤ r := by unfold Site.mergers; omega
  have two : x.length-k ≤ 2*q := by unfold Site.births at hx; omega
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

theorem fits {s : Boundary} {x y z : List ℕ} {k : ℕ} (flag : Bool)
    (a : Prefix i) (b : Prefix j) (d : Between i j x y z)
    (st : State i s) (small : s.held.length ≤ r)
    (balance : s.held.length+k = 2*j.l) :
    let p := i.strip j r q x y z
    ∃ moved core, p.Fits B (p.N/D) flag s k moved core := by
  intro p
  obtain ⟨moved,core,split,hm,left,right⟩ := st.split
  refine ⟨moved,core,?_⟩
  have avail : 2*j.l ≤ k+r := by omega
  have hr := h.sparse
  have he := h.here
  have hlo := h.low
  have hhi := h.high
  have ha := h.move
  have hp := h.pos
  have hw := h.width
  have hk := h.wide
  have hl := h.merge
  have hb := h.start
  have hn := st.size
  have hn' := split.length_eq
  rw [length_append] at hn'
  obtain ⟨hx,hy,hz⟩ := h.lengths a b d
  obtain ⟨bx,by',bz⟩ := h.blocks a b d
  have bd : Block (i.t-i.w) q moved := by
    intro v hv
    have := left v hv
    unfold Site.u at this
    omega
  have bo : Block (i.t-i.w+moved.length) (8*r) core := by
    intro v hv
    have := right v hv
    omega
  obtain ⟨hd,hf⟩ := density h avail x y z hx
  have rad := h.radius
  have hs : (s.active ++ x).Nodup := by
    have h' := b.distinctX
    rw [← d.xRanks] at h'
    have h'' := nodup_append.mp h'
    exact nodup_append.mpr ⟨st.distinct.of_append_right,h''.2.1,fun v hv w hw => h''.2.2 v (st.sub (mem_append_right _ hv)) w hw⟩
  have dy := b.distinctY
  have dz := b.clean
  rw [← d.yRanks] at dy
  rw [← d.payments] at dz
  have hm' : i.mergers j ≤ r := by unfold Site.mergers; omega
  have hb' : i.births j ≤ r := by unfold Site.births; omega
  refine ⟨?_,?_,rad.1,?_,?_,?_,hx,hy,hz,?_,hs,dy.of_append_right,dz.of_append_right,
    split,bd,bo,?_,bx,by',bz,?_,?_,?_,?_,?_,hd,hf⟩
  · change i.w ≤ i.t
    omega
  · change 20*q ≤ i.w
    omega
  · change 3*(2*(8*r)+2*i.mergers j) ≤ Nat.sqrt (i.w*q)
    omega
  · change 4*r+2*i.mergers j+i.births j ≤ 8*r
    omega
  · change 8*r ≤ q
    omega
  · change s.active.length+x.length+i.births j = 2*i.w+q+2*i.mergers j+k
    rw [hx]
    unfold Site.births Site.mergers
    omega
  · change s.active.length + 4*r ≤ 2*i.w + q
    omega
  · exact budget h rfl hx hy avail hm (by omega)
  · change moved.length ≤ i.w
    omega
  · change i.w+5*(i.w/10) < s.active.length
    omega
  · change 5*i.mergers j+6*(8*r) ≤ 2*(i.w/10)+1
    omega
  · intro _
    rw [st.y,a.sizeY]
    exact h.spare


#print axioms fits

end Cut.Opening.Prepare.Rest
