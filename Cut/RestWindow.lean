import Cut.RestFits

/-!
Trial marks with a nonempty resting set. Remove the same number
from the beginning of the trial block. They are below the compulsory
part of the next strip and serve as the dummy positions in the
moment calculation.
-/

namespace Cut.Opening.Prepare.Rest
open List Exchange

variable {B D N r q : ℕ} {i j : Site} {s : Boundary} {x y z : List ℕ}
    (h : Gap B D N r q i j)

include h

theorem window (a : Prefix i) (b : Prefix j) (d : Between i j x y z) (m : Last j)
    (st : State i s) (small : 20*j.a ≤ q) (large : 8*r ≤ j.a)
    (count : s.held.length ≤ j.e) :
    ∃ dummy marks, j.marks.Perm (dummy ++ marks) ∧ dummy.length = s.held.length ∧
      Window s (i.strip j r q x y z) marks j.u j.a j.e := by
  have lo := h.arriving
  have hr := h.sparse
  have hh := h.high
  have he := h.here
  have hp := h.pos
  have hw := h.wide
  have nu : i.births j ≤ r := by have := h.start; unfold Site.births; omega
  have len := (h.lengths a b d).1
  have hj := h.there
  have le : s.held.length ≤ j.marks.length := by rw [m.size]; omega
  obtain ⟨dummy,marks,p,n,block,_⟩ := m.band.cut m.distinct le
  have c := p.length_eq
  rw [length_append,n,m.size] at c
  have sub : marks ⊆ x := fun _ hv => h.incoming a d m (p.symm.subset (mem_append_right _ hv))
  have rest : s.held ⊆ i.x := fun _ hv => st.sub (mem_append_left _ hv)
  have simple := b.distinctX
  rw [← d.xRanks] at simple
  have sep : (s.held ++ marks).Nodup := nodup_append.mpr
    ⟨st.distinct.of_append_left,(p.nodup m.distinct).of_append_right,
      fun v hv w hw => (nodup_append.mp simple).2.2 v (rest hv) w (sub hw)⟩
  refine ⟨dummy,marks,p,n,by omega,by omega,by rw [st.x]; exact rest,count,
    sub,sep,?_,?_,?_,?_,?_,?_,?_⟩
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
  · intro v hv ht
    have mark := m.cover _ (d.xRanks ▸ mem_append_right _ hv) (h.late d _ hv ht)
    apply (mem_append.mp (p.subset mark)).resolve_left
    intro hit
    have := block _ hit
    change i.t+i.w+q+2*i.mergers j+q ≤ v at ht
    unfold Site.u at lo
    omega

omit h in
theorem ranks {dummy marks held : List ℕ}
    (b : Prefix j) (m : Last j) (count : (j.x.filter (· < j.t)).length = j.b)
    (ht : j.l + 2*j.e ≤ j.t)
    (oldMarks : held ⊆ j.x) (p : j.marks.Perm (dummy ++ marks))
    (num : dummy.length = held.length) :
    ∃ old extra, TrialRanks j.t j.l j.e ⟨j.x,j.y,j.z,held,marks⟩ old extra dummy := by
  have hl : j.l ≤ j.t := by omega
  let old := j.x.filter (· < j.t)
  let extra := j.x.filter (fun i => !(decide (i < j.t)))
  have split : (old ++ extra).Perm j.x := filter_append_perm _ _
  have hn := split.length_eq
  have ho : old.length = j.b := count
  rw [length_append,ho,b.sizeX] at hn
  have len : extra.length = j.l := by omega
  have high : ∀ i ∈ extra, j.t ≤ i := by
    intro i hi
    have := (mem_filter.mp hi).2
    simpa using this
  refine ⟨old,extra,hl,split.symm,b.distinctX,b.distinctY,b.clean,len,
    fun _ hi => le_of_lt (of_decide_eq_true (mem_filter.mp hi).2),high,?_,
    b.upperY,b.upperZ,?_,?_,?_,p.nodup m.distinct,num,?_,?_,?_⟩
  · intro i hi
    have ge := high i hi
    have hit := m.cover i (mem_filter.mp hi).1 (by omega)
    have he := m.band i hit
    rw [m.size] at he
    omega
  · change j.x.length = j.y.length+j.l
    rw [b.sizeX,b.sizeY]
  · change j.z.length = 2*j.y.length
    rw [b.sizeZ,b.sizeY]

  · change (held ++ marks).length = 2*j.l
    rw [length_append,← num,← length_append,← p.length_eq,m.size]
  · intro v hv
    have := b.upperX v (oldMarks hv)
    omega
  · intro v hv
    have := b.upperX v (m.sub (p.symm.subset (mem_append_left _ hv)))
    omega
  · intro v hv
    rw [← p.length_eq]
    exact m.band _ (p.symm.subset hv)

end Cut.Opening.Prepare.Rest
