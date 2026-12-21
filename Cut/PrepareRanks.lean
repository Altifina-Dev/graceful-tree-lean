import Cut.PrepareSize

/-!
Comparison between consecutive rank cutoffs. The old ends may have
come from any legal choice of replacements. Their two short-range
bounds suffice for the next strip.
-/

namespace Cut.Opening.Prepare
open List Exchange

structure Prefix (i : Site) : Prop where
  sizeX : i.x.length = i.b+i.l
  sizeY : i.y.length = i.b
  sizeZ : i.z.length = 2*i.b
  distinctX : i.x.Nodup
  distinctY : i.y.Nodup
  clean : i.z.Nodup
  upperX : ∀ a ∈ i.x, a ≤ i.t+i.l+i.e
  upperY : ∀ a ∈ i.y, a ≤ i.t+i.e
  upperZ : ∀ a ∈ i.z, a ≤ 2*i.t+i.e

structure Between (i j : Site) (x y z : List ℕ) : Prop where
  xRanks : i.x ++ x = j.x
  yRanks : i.y ++ y = j.y
  payments : i.z ++ z = j.z
  lowX : ∀ a ∈ x, i.t+i.l ≤ a+i.e
  lowY : ∀ a ∈ y, i.t ≤ a+i.e
  lowZ : ∀ a ∈ z, 2*i.t ≤ a+i.e

/-- The active marks after corrections. The moved ones have a short
support. Their complement still has a uniform small rank error. -/
structure State (i : Site) (s : Boundary) (moved core : List ℕ) : Prop where
  x : s.x = i.x
  y : s.y = i.y
  z : s.sums = i.z
  held : s.held = []
  split : s.active.Perm (moved ++ core)
  short : moved.length = i.a
  size : s.active.length = 2*i.l
  distinct : s.active.Nodup
  sub : s.active ⊆ i.x
  movedBand : ∀ a ∈ moved, i.u-13*i.a ≤ a ∧ a ≤ i.u
  coreBand : Block (i.t-i.l+i.a) (2*i.e) core

namespace Gap
variable {B D N r q : ℕ} {i j : Site} (h : Gap B D N r q i j)
    {s : Boundary} {moved core x y z : List ℕ}

include h

theorem lengths (a : Prefix i) (b : Prefix j) (d : Between i j x y z) :
    x.length = 2*i.w+q+i.births j ∧ y.length = 2*i.w+q+i.mergers j ∧
    z.length = 2*i.w+q+2*i.mergers j+(2*i.w+q) := by
  have hx := congrArg List.length d.xRanks
  have hy := congrArg List.length d.yRanks
  have hz := congrArg List.length d.payments
  rw [length_append,a.sizeX,b.sizeX] at hx
  rw [length_append,a.sizeY,b.sizeY] at hy
  rw [length_append,a.sizeZ,b.sizeZ] at hz
  have hc := h.count
  unfold Site.births Site.mergers at *
  omega

theorem blocks (a : Prefix i) (b : Prefix j) (d : Between i j x y z) :
    Block (i.t+i.w) (4*r) x ∧ Block i.t (8*r) y ∧ Block (2*i.t) (4*r) z := by
  have hi := h.here
  have hj := h.there
  have lo := h.low
  have up := h.high
  have next := h.nextHigh
  have hr := h.pos
  have ht := h.lengths a b d
  unfold Site.births Site.mergers at *
  refine ⟨?_,?_,?_⟩
  · intro a ha
    have := d.lowX _ ha
    have := b.upperX a (d.xRanks ▸ mem_append_right _ ha)
    omega
  · intro a ha
    have := d.lowY _ ha
    have := b.upperY a (d.yRanks ▸ mem_append_right _ ha)
    omega
  · intro a ha
    have := d.lowZ _ ha
    have := b.upperZ a (d.payments ▸ mem_append_right _ ha)
    omega

theorem markBounds (st : State i s moved core) :
    Block (i.t-i.w) q moved ∧ Block (i.t-i.w+moved.length) (8*r) core := by
  have hr := h.sparse
  have he := h.here
  have hlo := h.low
  have hhi := h.high
  have ha := h.move
  have hm := st.short
  have hp := h.pos
  have hw := h.width
  have hk := h.wide
  constructor
  · intro a hit
    have := st.movedBand a hit
    unfold Site.u at this
    omega
  · intro a hit
    have := st.coreBand a hit
    omega

theorem fits (a : Prefix i) (b : Prefix j) (d : Between i j x y z)
    (st : State i s moved core) :
    let p := i.strip j r q x y z
    p.Fits B (p.N/D) true s (2*j.l) moved core := by
  intro p
  have hr := h.sparse
  have he := h.here
  have hlo := h.low
  have hhi := h.high
  have ha := h.move
  have hm := st.short
  have hp := h.pos
  have hw := h.width
  have hk := h.wide
  have hl := h.merge
  have hb := h.start
  have hn := st.size
  have hn' := st.split.length_eq
  rw [length_append] at hn'
  obtain ⟨hx,hy,hz⟩ := h.lengths a b d
  obtain ⟨bx,by',bz⟩ := h.blocks a b d
  obtain ⟨bd,bo⟩ := h.markBounds st
  obtain ⟨hd,hf⟩ := h.density x y z hx
  have rad := h.radius
  have hs : (s.active ++ x).Nodup := by
    have h' := b.distinctX
    rw [← d.xRanks] at h'
    have h'' := nodup_append.mp h'
    exact nodup_append.mpr ⟨st.distinct,h''.2.1,fun v hv w hw => h''.2.2 v (st.sub hv) w hw⟩
  have dy := b.distinctY
  have dz := b.clean
  rw [← d.yRanks] at dy
  rw [← d.payments] at dz
  have hm' : i.mergers j ≤ r := by unfold Site.mergers; omega
  have hb' : i.births j ≤ r := by unfold Site.births; omega
  refine ⟨?_,?_,rad.1,?_,?_,?_,hx,hy,hz,?_,hs,dy.of_append_right,dz.of_append_right,
    st.split,bd,bo,?_,bx,by',bz,?_,?_,?_,?_,?_,hd,hf⟩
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
  · change s.active.length+x.length+i.births j = 2*i.w+q+2*i.mergers j+2*j.l
    rw [hx,hn]
    unfold Site.births Site.mergers
    omega
  · change s.active.length + 4*r ≤ 2*i.w + q
    omega
  · exact h.budget rfl hx hy rfl hm (by omega)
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

end Gap
end Cut.Opening.Prepare
