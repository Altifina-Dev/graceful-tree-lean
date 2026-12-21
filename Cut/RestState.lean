import Cut.ScheduleJoin

/-!
A resting path keeps its two old endpoints. Removing these endpoints
from the current set of marks never expands the two bands containing
the other marks, even when some of the moved marks are removed.
-/

namespace Cut.Opening.Prepare.Rest
open List

structure State (i : Site) (s : Boundary) : Prop where
  x : s.x = i.x
  y : s.y = i.y
  z : s.sums = i.z
  size : s.held.length + s.active.length = 2*i.l
  distinct : (s.held ++ s.active).Nodup
  sub : s.held ++ s.active ⊆ i.x
  split : ∃ moved core, s.active.Perm (moved ++ core) ∧ moved.length ≤ i.a ∧
    (∀ v ∈ moved, i.u-13*i.a ≤ v ∧ v ≤ i.u) ∧
    (∀ v ∈ core, i.t-i.l+i.a ≤ v+2*i.e ∧ v < i.t+i.l+2*i.e)

variable {i j : Site} {s : Boundary} {B D N r q : ℕ} {d : Bool}
    {x y z moved core new live : List ℕ}

theorem from_direct (st : Prepare.State i s moved core) (fit : i.l ≤ i.t) :
    State i s := by
  refine ⟨st.x,st.y,st.z,by rw [st.held,st.size]; simp,
    by rw [st.held,nil_append]; exact st.distinct,by rw [st.held,nil_append]; exact st.sub,
    moved,core,st.split,st.short.le,st.movedBand,?_⟩
  intro v hv
  have a := st.split.length_eq
  rw [length_append,st.size,st.short] at a
  have := st.coreBand v hv
  omega

private theorem restrict_split {xs ys a b : List ℕ} (h : xs.Perm (a ++ b))
    (hd : xs.Nodup) (he : ys.Nodup) (sub : ys ⊆ xs) :
    ∃ c d, ys.Perm (c ++ d) ∧ c ⊆ a ∧ d ⊆ b ∧ c.length ≤ a.length := by
  let c := a.filter (· ∈ ys)
  let d := b.filter (· ∈ ys)
  have simple : (c ++ d).Nodup := by
    unfold c d
    rw [← filter_append]
    exact (h.nodup hd).filter _
  refine ⟨c,d,(perm_ext_iff_of_nodup he simple).mpr ?_,fun _ h => (mem_filter.mp h).1,fun _ h => (mem_filter.mp h).1,
    length_filter_le _ _⟩
  intro v
  simp only [c,d,mem_append,mem_filter,decide_eq_true_eq]
  exact ⟨fun hv => (mem_append.mp (h.subset (sub hv))).imp
    (fun p => ⟨p,hv⟩) (fun p => ⟨p,hv⟩),fun hv => hv.elim And.right And.right⟩

theorem State.hold (st : State i s) (a : Allowed B d s new live) :
    State i (s.hold new live) := by
  have p : (new ++ live).Perm s.active := by
    unfold Allowed at a
    split at a
    · simp [a.1,a.2]
    exact a.1
  have e : ((s.held ++ new) ++ live).Perm (s.held ++ s.active) := by
    rw [append_assoc]
    exact p.append_left _
  have ok := e.symm.nodup st.distinct
  have sub : live ⊆ s.active := fun _ h => p.subset (mem_append_right _ h)
  obtain ⟨m,c,perm,num,u,v⟩ := st.split
  obtain ⟨m',c',r,small,other,l⟩ :=
    restrict_split perm st.distinct.of_append_right ok.of_append_right sub
  refine ⟨st.x,st.y,st.z,?_,ok,fun _ h => st.sub (e.subset h),m',c',r,l.trans num,
    fun _ h => u _ (small h), fun _ h => v _ (other h)⟩
  have len := e.length_eq
  simp only [length_append] at len
  rw [← length_append] at len
  exact len.trans st.size

theorem State.next (st : State i s) (d : Between i j x y z) {marks keep part ms : List ℕ}
    (ht : j.l + 2*j.e ≤ j.t)
    (len : s.held.length + marks.length = 2*j.l)
    (perm : (keep ++ part).Perm marks) (partLen : part.length = j.a)
    (coreBand : Block (j.u+2*j.e+j.a) (2*j.e) keep) (msLen : ms.length = j.a)
    (band : ∀ v ∈ ms, j.u-13*j.a ≤ v ∧ v ≤ j.u-j.a)
    (marked : (i.strip j r q x y z).Marked (keep ++ ms))
    (fresh : (s.held ++ (keep ++ ms)).Nodup) :
    State j ((i.strip j r q x y z).step s (keep ++ ms)) := by
  have num := perm.length_eq
  rw [length_append,partLen] at num
  rw [show j.u+2*j.e+j.a = j.t-j.l+j.a by unfold Site.u; omega] at coreBand
  refine ⟨?_,?_,?_,?_,fresh,?_,ms,keep,perm_append_comm,msLen.le,?_,?_⟩
  · change s.x ++ x = j.x
    rw [st.x,d.xRanks]
  · change s.y ++ y = j.y
    rw [st.y,d.yRanks]
  · change s.sums ++ z = j.z
    rw [st.z,d.payments]
  · change s.held.length + (keep ++ ms).length = 2*j.l
    rw [length_append,msLen,num,len]
  · intro v hv
    change v ∈ s.held ++ (keep ++ ms) at hv
    rw [← d.xRanks]
    rcases mem_append.mp hv with h|h
    · exact mem_append_left _ (st.sub (mem_append_left _ h))
    exact mem_append_right _ (marked.sub h)
  · intro v hv
    have := band _ hv
    omega
  · intro v hv
    have := coreBand _ hv
    omega

end Cut.Opening.Prepare.Rest
