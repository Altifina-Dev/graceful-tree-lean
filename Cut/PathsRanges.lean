import Cut.PathsRanks

/-!
Interval ranges sufficient for a layer. No sorted lists, sum partition,
pairings, or local omission counts are required. The displacement budget
uses a larger tolerance E only on the moved marks and the overlap.
-/

namespace Cut.Opening
open List Exchange

def Layer.first (L : Layer) (s : Boundary) := s.active ++ L.starts ++ L.doubled
def Layer.second (L : Layer) := L.doubled ++ L.finish
def Layer.tail (L : Layer) := L.starts ++ L.doubled
def Layer.m (L : Layer) := 2*L.w + L.q

structure Ranges (B e δ E : ℕ) (direct : Bool) (s : Boundary) (L : Layer)
    (moved core : List ℕ) : Prop where
  width : L.w ≤ L.t
  excess : 20*L.q ≤ L.w
  large : 300 ≤ Nat.sqrt (L.w*L.q)
  sparse : 3*L.loss ≤ Nat.sqrt (L.w*L.q)
  loss : 2*δ+2*L.mergers ≤ L.loss
  radius : L.w+L.q+7*Nat.sqrt (L.w*L.q) ≤ L.N
  tolerance : δ ≤ E
  contains : L.w+2*L.q+2*L.mergers+E ≤ L.N
  sizeX : (L.first s).length = L.m + 2*L.mergers
  sizeY : L.y.length = L.m + L.mergers
  sizeZ : L.second.length = L.m
  sizeLow : L.lower.length = L.m + 2*L.mergers
  sizeHigh : L.upper.length = L.m
  distinctX : (L.first s).Nodup
  distinctY : L.y.Nodup
  distinctZ : L.second.Nodup
  clean : (L.lower ++ L.upper).Nodup
  old : s.active.Perm (moved ++ core)
  displaced : Block (L.t-L.w) E moved
  ordinary : Block (L.t-L.w+moved.length) δ core
  overlap : Block (L.t-L.w+s.active.length) E L.tail
  y : Block L.t δ L.y
  second : Block (L.t+L.w) δ L.second
  lower : Block (2*L.t) δ L.lower
  upper : Block (2*L.t+L.m) δ L.upper
  total : 20*(L.m+2*(moved.length*E + core.length*δ + L.tail.length*E +
    L.y.length*δ + L.lower.length*δ + 5*(L.mergers*L.m))) ≤ L.w*L.q
  unit : L.unit = L.w/10
  left : moved.length ≤ L.w
  right : L.w+5*L.unit < s.active.length
  room : 5*L.mergers+6*δ ≤ 2*L.unit+1
  spare : direct = true →
    4*s.y.length + (B+1)*(4*L.mergers+2*δ) ≤ (B+1)*(2*L.unit+1)
  dense : 2*L.N+1+L.doubled.length ≤ L.m+e
  few : 2*e+L.doubled.length ≤ L.N+1
  target : (L.add s).balanced

namespace Ranges
variable {B e δ E : ℕ} {direct : Bool} {s : Boundary} {L : Layer} {moved core : List ℕ}
    (h : Ranges B e δ E direct s L moved core)

include h

theorem before : Before L.N L.t L.w L.q L.loss L.mergers
    (L.first s) L.y L.second L.lower L.upper := by
  have ht := h.width
  have hw := h.contains
  have hd := h.tolerance
  have hm : L.m = 2*L.w+L.q := rfl
  have fit := band_fits h.excess h.large
  have hx : (L.first s).Perm (moved ++ core ++ L.tail) := by
    unfold Layer.first Layer.tail
    rw [append_assoc]
    exact h.old.append_right _
  have last : Block (L.t-L.w+(moved ++ core).length) E L.tail := by
    rw [← h.old.length_eq]
    exact h.overlap
  have full := ((h.displaced.join (h.ordinary.relax hd)).join last).perm hx.symm
  refine ⟨ht,h.excess,h.large,h.sparse,h.radius,h.sizeX,h.sizeY,h.sizeZ,h.sizeLow,
    h.sizeHigh,h.distinctX,h.distinctY,h.distinctZ,h.clean,
    full.near (by omega) (by rw [h.sizeX]; omega),
    h.y.near (by omega) (by rw [h.sizeY]; omega),
    h.second.near (by omega) (by rw [h.sizeZ]; omega),
    h.lower.near (by omega) (by rw [h.sizeLow]; omega),
    h.upper.near (by omega) (by rw [h.sizeHigh]; omega), ?_, ?_, ?_, by omega⟩
  · obtain ⟨xs,px,ex⟩ := first_error hx h.distinctX h.displaced h.ordinary last
    obtain ⟨ys,py,ey⟩ := h.y.order h.distinctY
    obtain ⟨zs,pz,ez⟩ := h.lower.order h.clean.of_append_left
    have := h.total
    refine ⟨xs,ys,zs,px,py,pz,?_⟩
    rw [← hm]
    omega
  · intro d r
    have low : 2*L.t ≤ d-6*r := by unfold d r; omega
    have hi : d-5*r < 2*L.t+L.lower.length := by
      have := h.large
      rw [h.sizeLow]
      unfold d r
      omega
    exact (Nat.add_le_add_right (h.lower.holes h.clean.of_append_left low hi) _).trans h.loss
  · intro d r
    have low : 2*L.t+L.m ≤ d+2*r := by unfold d; omega
    have hi : d+7*r < 2*L.t+L.m+L.upper.length := by
      rw [h.sizeHigh]
      unfold d r
      omega
    exact (h.upper.holes h.clean.of_append_right low hi).trans (by have := h.loss; omega)

theorem ready : Ready B e direct s L := by
  have hw := h.width
  have hu := h.unit
  have hm : L.m = 2*L.w+L.q := rfl
  have large := h.large
  have pos : 0 < L.w := by
    by_contra hn
    rw [show L.w = 0 by omega, zero_mul, Nat.sqrt_zero] at large
    omega
  have old := h.old.length_eq
  rw [length_append] at old
  have hcore := (h.old.nodup h.distinctX.of_append_left.of_append_left).of_append_right
  have hc := h.ordinary.candidates (t := L.t) (r := L.unit) hcore
    (by have := h.left; omega) (by have := h.right; omega)
  have he := (h.old.filter (inBand L.t L.unit)).length_eq
  rw [filter_append,length_append] at he
  have count : 2*L.unit+1 ≤ L.candidates s + 2*δ := by
    unfold Layer.candidates
    omega
  have hr := h.room
  refine ⟨h.before,by omega,?_,?_,h.dense,h.few,h.target⟩
  · intro hd
    have a := h.spare hd
    have b := a.trans (Nat.mul_le_mul_left (B+1) count)
    rw [Nat.mul_add (B+1) (4*L.mergers), Nat.mul_add (B+1) (L.candidates s)] at b
    omega
  · have hy := h.y.holes (a := L.t+10*L.unit) (b := L.t+12*L.unit) h.distinctY
      (by omega) (by rw [h.sizeY]; omega)
    have hz := h.lower.holes (a := 2*L.t+13*L.unit) (b := 2*L.t+17*L.unit)
      h.clean.of_append_left (by omega) (by rw [h.sizeLow]; omega)
    omega

end Ranges

#print axioms Ranges.ready

end Cut.Opening
