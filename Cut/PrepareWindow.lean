import Cut.PrepareRanks

/-!
Trial and final rank blocks. All the trial marks are new, and enough
of the final marks lie in the initial interval of the incoming strip
to start any additional paths.
-/

namespace Cut.Opening.Prepare
open List Exchange

structure Last (j : Site) : Prop where
  size : j.marks.length = 2*j.l
  distinct : j.marks.Nodup
  sub : j.marks ⊆ j.x
  band : Block (j.t-j.l) j.e j.marks
  cover : ∀ a ∈ j.x, j.t ≤ a+j.l → a ∈ j.marks

namespace Gap
variable {B D N r q : ℕ} {i j : Site} (h : Gap B D N r q i j)
    {s : Boundary} {moved core x y z : List ℕ}

include h

theorem arriving : j.l + 2*j.e ≤ j.t ∧
    i.t+i.w+q ≤ j.u+6*r ∧ j.u ≤ i.t+i.w+q+4*r ∧
    i.w ≤ j.u ∧ i.w ≤ j.l+2*r := by
  have hr := h.sparse
  have hl := h.low
  have hh := h.high
  have hd := h.merge
  have hb := h.start
  have hn := h.there
  have hm := h.nextLow
  have hp := h.nextHigh
  have ht := h.width
  have hw := h.wide
  unfold Site.mergers at hm hp
  unfold Site.u
  omega

theorem incoming (a : Prefix i) (d : Between i j x y z) (m : Last j) : j.marks ⊆ x := by
  have lo := h.arriving
  have hr := h.sparse
  have hh := h.high
  have he := h.here
  have hp := h.pos
  intro v hv
  have sub := m.sub hv
  rw [← d.xRanks] at sub
  rcases mem_append.mp sub with old | new
  · have := a.upperX _ old
    have := m.band _ hv
    unfold Site.u at lo
    omega
  · exact new

theorem late (_d : Between i j x y z) :
    ∀ v ∈ x, (i.strip j r q x y z).cutoff ≤ v → j.t ≤ v+j.l := by
  have lo := h.arriving
  have hr := h.sparse
  have he := h.there
  intro v _ hv
  unfold Site.u at lo
  change i.t+i.w+q+2*i.mergers j+q ≤ v at hv
  omega

theorem final (a : Prefix i) (d : Between i j x y z) (m : Last j) :
    (i.strip j r q x y z).Marked j.marks := by
  have lo := h.arriving
  have hr := h.sparse
  have he := h.there
  have hp := h.pos
  have hw := h.wide
  have nu : i.births j ≤ r := by have := h.start; unfold Site.births; omega
  refine ⟨m.distinct,h.incoming a d m,?_,fun v hv ht =>
    m.cover _ (d.xRanks ▸ mem_append_right _ hv) (h.late d _ hv ht)⟩
  let cutoff := (i.strip j r q x y z).cutoff
  have ok : i.births j ≤ j.marks.length := by rw [m.size]; omega
  obtain ⟨xs,ys,perm,len,bounds,_⟩ := m.band.cut m.distinct ok
  have eq : xs.filter (· < cutoff) = xs := filter_eq_self.mpr (by
    intro i' hi
    have := bounds _ hi
    apply decide_eq_true
    change i' < i.t+i.w+q+2*i.mergers j+q
    unfold Site.u at lo
    omega)
  change i.births j ≤ (j.marks.filter (· < cutoff)).length
  rw [(perm.filter _).length_eq,filter_append,eq,length_append,len]
  omega

theorem window (a : Prefix i) (b : Prefix j) (d : Between i j x y z) (m : Last j)
    (st : State i s moved core) (small : 20*j.a ≤ q) (large : 8*r ≤ j.a) :
    Window s (i.strip j r q x y z) j.marks j.u j.a j.e := by
  have lo := h.arriving
  have hr := h.sparse
  have hh := h.high
  have he := h.here
  have hp := h.pos
  have hw := h.wide
  have nu : i.births j ≤ r := by have := h.start; unfold Site.births; omega
  have len := (h.lengths a b d).1
  refine ⟨by omega,by rw [m.size]; omega,by simp [st.held],by simp [st.held],
    h.incoming a d m,by rw [st.held,nil_append]; exact m.distinct,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [st.x]
    intro v hv
    have := a.upperX _ hv
    omega
  · change i.t+i.w+13*j.a ≤ j.u
    omega
  · change j.u ≤ i.t+i.w+x.length
    omega
  · change 2*(4*r) ≤ j.a
    omega
  · change i.births j ≤ j.a
    omega
  · change j.u+2*j.a < i.t+i.w+q+2*i.mergers j+q
    omega
  · exact fun v hv ht => m.cover _ (d.xRanks ▸ mem_append_right _ hv) (h.late d _ hv ht)

end Gap

theorem State.next {i j : Site} {s : Boundary} {moved core x y z : List ℕ}
    (st : State i s moved core) (d : Between i j x y z) (m : Last j)
    {r q : ℕ} {keep part ms : List ℕ} (ht : j.l + 2*j.e ≤ j.t)
    (perm : (keep ++ part).Perm j.marks) (partLen : part.length = j.a)
    (coreBand : Block (j.u+2*j.e+j.a) (2*j.e) keep) (msLen : ms.length = j.a)
    (band : ∀ v ∈ ms, j.u-13*j.a ≤ v ∧ v ≤ j.u-j.a)
    (marked : (i.strip j r q x y z).Marked (keep ++ ms)) :
    State j ((i.strip j r q x y z).step s (keep ++ ms)) ms keep := by
  have len := perm.length_eq
  rw [length_append,partLen,m.size] at len
  rw [show j.u+2*j.e+j.a = j.t-j.l+j.a by unfold Site.u; omega] at coreBand
  refine ⟨?_,?_,?_,st.held,perm_append_comm,msLen,?_,marked.distinct,?_,?_,coreBand⟩
  · change s.x ++ x = j.x
    rw [st.x,d.xRanks]
  · change s.y ++ y = j.y
    rw [st.y,d.yRanks]
  · change s.sums ++ z = j.z
    rw [st.z,d.payments]
  · change (keep ++ ms).length = 2*j.l
    rw [length_append,msLen,len]
  · exact fun _ hi => d.xRanks ▸ mem_append_right _ (marked.sub hi)
  · intro v hv
    have := band _ hv
    omega

#print axioms Gap.window
#print axioms Gap.final
#print axioms State.next

end Cut.Opening.Prepare
