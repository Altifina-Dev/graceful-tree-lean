import Cut.PrepareWidth

/-!
Direct strips admit a fixed sequence of rank cutoffs. The geometric
checks at these sites are independent of every decision in the path
construction, including the choice of replacement marks.
-/

namespace Cut.Opening.Prepare
open List Exchange

structure End (G : Goal) (j : Site) : Prop where
  ranks : Prefix j
  ends : Last j
  x : j.x.Perm G.x
  y : j.y.Perm G.y
  z : j.z.Perm G.sums
  marks : j.marks.Perm G.marks

/-- A fixed list of proper intermediate sites, followed by one last
direct step. For each gap the three lists are just the new ranks. -/
def Track (B D N : ℕ) (G : Goal) (last : Site) : List Site → Site → Prop
  | [], i => End G last ∧ ∃ (r q : ℕ) (x y z : List ℕ), Gap B D N r q i last ∧
      Between i last x y z
  | j :: js, i => Interior G j ∧
      (∃ (r q : ℕ) (x y z : List ℕ), Gap B D N r q i j ∧ Between i j x y z ∧
        20*j.a ≤ q ∧ 8*r ≤ j.a) ∧ Track B D N G last js j

private theorem hold_direct {B : ℕ} {s : Boundary} {new live : List ℕ}
    (h : Allowed B true s new live) : s.hold new live = s := by
  change new = [] ∧ live = s.active at h
  simp [Boundary.hold,h.1,h.2]

theorem Track.geometry {B D N : ℕ} {G : Goal} {i last : Site} {js : List Site}
    {s : Boundary} {moved core : List ℕ} (h : Track B D N G last js i)
    (hg : G.simple) (a : Prefix i) (st : State i s moved core) :
    Geometry B D N G true (js.map (fun _ => true)) s := by
  induction js generalizing i s moved core with
  | nil =>
    rw [Track] at h
    obtain ⟨final,r,q,x,y,z,gap,between⟩ := h
    rw [map_nil,Geometry]
    intro new live allow
    rw [hold_direct allow]
    let p := i.strip last r q x y z
    have large : N ≤ p.N := gap.large.trans (by simp only [p,Strip.N,Site.strip]; omega)
    have fit := gap.fits a final.ranks between st
    rw [← final.ends.size] at fit
    refine ⟨p,moved,core,last.marks,id,id,large,fit,gap.final a between final.ends,?_⟩
    constructor <;> simp only [p,Strip.step,Site.strip,st.x,st.y,st.z,st.held,between.xRanks,
      between.yRanks,between.payments,map_nil,append_nil,nil_append]
    · exact final.x
    · exact final.y
    · exact final.z
    · exact final.marks
  | cons j js ih =>
    rw [Track] at h
    obtain ⟨site,⟨r,q,x,y,z,gap,between,small,large⟩,next⟩ := h
    rw [map_cons,Geometry]
    intro new live allow
    rw [hold_direct allow]
    let p := i.strip j r q x y z
    have hn : N ≤ p.N := gap.large.trans (by simp only [p,Strip.N,Site.strip]; omega)
    have fit := gap.fits a site.ranks between st
    rw [← site.ends.size] at fit
    refine ⟨p,moved,core,j.marks,j.u,j.a,j.e,hn,fit,
      site.width hg a gap between st small large,?_⟩
    intro keep part ms perm len _ bounds num band marks _ _
    exact ih next site.ranks (st.next between site.ends gap.arriving.1 perm len bounds num band marks)

def initial (d l : ℕ) : Site :=
  let b := (2*d+1)*l*l
  let w := (2*d+1)*l
  let s := squareStart d l
  ⟨b,b,w,w,d,0,s.x,s.y,s.sums,s.active⟩

theorem initial_prefix (d l : ℕ) : Prefix (initial d l) := by
  let b := (2*d+1)*l*l
  let w := (2*d+1)*l
  constructor
  · exact length_range
  · exact length_range
  · change (interval d (2*b)).length = 2*b
    rw [interval,length_map,length_range]
  · exact nodup_range
  · exact nodup_range
  · exact interval_nodup _ _
  · intro v hv
    change v ∈ range (b+w) at hv
    change v ≤ b+w+d
    have := mem_range.mp hv
    omega
  · intro v hv
    change v ∈ range b at hv
    change v ≤ b+d
    have := mem_range.mp hv
    omega
  · intro v hv
    change v ∈ interval d (2*b) at hv
    change v ≤ 2*b+d
    have := mem_interval_iff.mp hv
    omega

theorem initial_state {d l : ℕ} (hl : 0 < l) :
    State (initial d l) (squareStart d l) [] (squareStart d l).active := by
  let b := (2*d+1)*l*l
  let w := (2*d+1)*l
  have hw : w ≤ b := Nat.le_mul_of_pos_right _ hl
  refine ⟨rfl,rfl,rfl,rfl,Perm.refl _,rfl,?_,interval_nodup _ _,?_,by simp,?_⟩
  · change (interval (b-w) (2*w)).length = 2*w
    rw [interval,length_map,length_range]
  · change interval (b-w) (2*w) ⊆ range (b+w)
    intro i hi
    have := mem_interval_iff.mp hi
    exact mem_range.mpr (by omega)
  · change Block (b-w+0) (2*d) (interval (b-w) (2*w))
    intro i hi
    have := mem_interval_iff.mp hi
    rw [interval,length_map,length_range]
    omega

#print axioms Track.geometry
#print axioms initial_state

end Cut.Opening.Prepare
