import Cut.RestFits
import Cut.ReserveEndsAdjust

/-!
The reserved pairs reduce the last rank increment by one per
resting end. Doubling the rank error accommodates this loss. The
marks at the last cutoff are the unreserved marks of the goal.
-/

namespace Cut.Opening.Prepare.Rest
open List Exchange Schedule

variable {B D N r q m : ℕ} {i j : Cutoff}

/-- The lower step bound leaves enough room for the original
replacement band even after the last rank increment is shortened. -/
theorem move_room {n w : ℕ} (hn : 1000000000 ≤ n) (hw : 100*n*n ≤ w)
    (hi : Schedule.Shape i n w) (low : (2*n+30)*w ≤ n*(j.t-i.t))
    (h : Gap B D N r q (scalar i) (scalar j)) (few : m ≤ r) :
    20*i.a+m ≤ q := by
  have up : j.t ≤ i.t+2*i.w+q+(i.l-j.l)+r := h.nextHigh
  have mer : i.l ≤ j.l+r := h.merge
  have width := hi.upper
  have len : j.t-i.t ≤ 2*w+4*unit w n+q+2*r := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  linarith only [Nat.mul_le_mul_left n len,low,(precision hn hw).2.1,hi.moves,
    Nat.mul_le_mul_left n h.sparse,Nat.mul_le_mul_left n few,
    Nat.zero_le (n*r),Nat.zero_le (n*unit w n),Nat.zero_le w]

theorem adjust_gap (h : Gap B D N r q (scalar i) (scalar j))
    (wide : 300000*r ≤ q) (few : m ≤ r) (move : 20*i.a+m ≤ q) :
    Gap B D N (2*r) (q-m) (scalar i) (scalar (adjust j m)) := by
  have pos := h.pos
  have count : j.b = i.b+2*i.w+q+(i.l-j.l) := h.count
  have left : i.t+2*i.w+q+(i.l-j.l) ≤ j.t+r := h.nextLow
  have right : j.t ≤ i.t+2*i.w+q+(i.l-j.l)+r := h.nextHigh
  have le : r ≤ 2*r := by omega
  refine ⟨h.denom,h.large,h.width,h.room,by omega,by omega,
    (Nat.mul_le_mul_left _ (Nat.sub_le q m)).trans h.scale,
    h.low.trans (Nat.add_le_add_left le _),h.high.trans (Nat.add_le_add_left le _),
    h.merge.trans (Nat.add_le_add_left le _),h.start.trans (Nat.add_le_add_left le _),
    h.here.trans le,h.there.trans le,?_,?_,?_,?_⟩ <;>
    simp only [scalar,Cutoff.site,adjust,Site.mergers] <;> omega

private theorem final_marks {i j : Site} {x y z marks : List ℕ}
    (h : Gap B D N r q i j) (a : Prefix i) (d : Between i j x y z)
    (distinct : marks.Nodup) (sub : marks ⊆ j.x) (band : Block (j.t-j.l) j.e marks)
    (size : marks.length+m = 2*j.l) (few : m ≤ r)
    (cover : ∀ v ∈ j.x, j.t ≤ v+j.l → v ∈ marks) :
    (i.strip j r q x y z).Marked marks := by
  have lo := h.arriving
  have hr := h.sparse
  have he := h.there
  have hp := h.pos
  have hw := h.wide
  have nu : i.births j ≤ r := by have := h.start; unfold Site.births; omega
  refine ⟨distinct,?_,?_,fun v hv ht =>
    cover _ (d.xRanks ▸ mem_append_right _ hv) (h.late d _ hv ht)⟩
  · have hh := h.high
    have err := h.here
    intro v hv
    have hit := sub hv
    rw [← d.xRanks] at hit
    rcases mem_append.mp hit with old | new
    · have := a.upperX _ old
      have := band _ hv
      unfold Site.u at lo
      omega
    · exact new
  · let cutoff := (i.strip j r q x y z).cutoff
    have ok : i.births j ≤ marks.length := by omega
    obtain ⟨xs,ys,perm,len,bounds,_⟩ := band.cut distinct ok
    have eq : xs.filter (· < cutoff) = xs := filter_eq_self.mpr (by
      intro v hv
      have := bounds _ hv
      apply decide_eq_true
      change v < i.t+i.w+q+2*i.mergers j+q
      unfold Site.u at lo
      omega)
    change i.births j ≤ (marks.filter (· < cutoff)).length
    rw [(perm.filter _).length_eq,filter_append,eq,length_append,len]
    omega

variable {G : Goal} {s : Boundary} {f g : ℕ → ℕ}

theorem finish_step
    (out : Adjusted (trim G s.held f g) (adjust j s.held.length) s.held.length)
    (rem : Removed G s.held f g) (hg : G.simple) (sorted : Sorted G)
    (st : State (i.site (trim G s.held f g)) s) (loc : i.Local (trim G s.held f g))
    (h : Gap B D N r q (scalar i) (scalar j))
    (wide : 300000*r ≤ q) (few : s.held.length ≤ r) (move : 20*i.a+s.held.length ≤ q) :
    ∃ (p : Strip) (moved core marks : List ℕ), N ≤ p.N ∧
      p.Fits B (p.N/D) true s marks.length moved core ∧
      p.Marked marks ∧ Completion G (p.step s marks) f g := by
  let A := trim G s.held f g
  let e := adjust j s.held.length
  have clean : A.simple := trim_simple hg
  have order : Sorted A := trim_sorted sorted
  have gap := (adjust_gap h wide few move).on_lists A
  have a := loc.ranks clean order
  obtain ⟨x,y,z,d⟩ := loc.between clean order gap
  have small : s.held.length ≤ 2*r := by omega
  have balance : s.held.length + A.marks.length = 2*(e.site A).l :=
    (Nat.add_comm _ _).trans out.marks
  obtain ⟨moved,core,fit⟩ := fits gap true a out.ranks d st small balance
  let p := (i.site A).strip (e.site A) (2*r) (q-s.held.length) x y z
  have large : N ≤ p.N := gap.large.trans (by simp only [p,Strip.N,Site.strip]; omega)
  have fx : (e.site A).x = A.x := take_of_length_le out.x.le
  have fy : (e.site A).y = A.y := take_of_length_le out.y.le
  have fz : (e.site A).z = A.sums := take_of_length_le out.sums.le
  refine ⟨p,moved,core,A.marks,large,fit,?_,?_⟩
  · exact final_marks gap a d clean.2.2.2 (by rw [fx]; exact out.sub) out.band out.marks
      small (by rw [fx]; exact out.cover)
  · constructor <;> simp only [p,Strip.step,Site.strip,st.x,st.y,st.z,d.xRanks,d.yRanks,d.payments]
    · rw [fx]; exact rem.x
    · rw [fy]; exact rem.y
    · rw [fz]; exact rem.sums
    · exact perm_append_comm.trans rem.marks

theorem finish_geometry
    (out : Adjusted (trim G s.held f g) (adjust j s.held.length) s.held.length)
    (rem : Removed G s.held f g) (hg : G.simple) (sorted : Sorted G)
    (st : State (i.site (trim G s.held f g)) s) (loc : i.Local (trim G s.held f g))
    (h : Gap B D N r q (scalar i) (scalar j))
    (wide : 300000*r ≤ q) (few : s.held.length ≤ r) (move : 20*i.a+s.held.length ≤ q) :
    Geometry B D N G true [] s := by
  rw [Geometry]
  intro new live allow
  change new = [] ∧ live = s.active at allow
  have eq : s.hold new live = s := by simp [Boundary.hold,allow.1,allow.2]
  rw [eq]
  obtain ⟨p,moved,core,marks,large,fit,mark,comp⟩ :=
    finish_step out rem hg sorted st loc h wide few move
  exact ⟨p,moved,core,marks,f,g,large,fit,mark,comp⟩

#print axioms move_room
#print axioms finish_step
#print axioms finish_geometry

end Cut.Opening.Prepare.Rest
