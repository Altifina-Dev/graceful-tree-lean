import Cut.PrepareCounts

/-!
Use a cutoff t, a prefix count b, and the prescribed widths to
construct the actual sites by taking prefixes of the three free lists.
No choice of trial ranks or strip lists remains.
-/

namespace Cut.Opening.Prepare
open List Exchange

structure Sorted (G : Goal) : Prop where
  x : G.x.Pairwise (· < ·)
  y : G.y.Pairwise (· < ·)
  z : G.sums.Pairwise (· < ·)

structure Cutoff where
  t : ℕ
  b : ℕ
  l : ℕ
  w : ℕ
  e : ℕ
  a : ℕ

namespace Cutoff

def site (j : Cutoff) (G : Goal) : Site :=
  ⟨j.t,j.b,j.l,j.w,j.e,j.a,G.x.take (j.b+j.l),G.y.take j.b,G.sums.take (2*j.b),
    (G.x.take (j.b+j.l)).drop (j.b-j.l)⟩

/-- At the final site the lists end at the cutoff ranks specified
here. At intermediate sites we use the same local tests. -/
structure Local (j : Cutoff) (G : Goal) : Prop where
  room : j.l+j.e ≤ j.t
  below : j.l ≤ j.b
  rank : before j.t G.x = j.b
  xLow : holes G.x (j.t-j.l-j.e) (j.t-1) ≤ j.e
  xHigh : holes G.x j.t (j.t+j.l+j.e-1) ≤ j.e
  y : Close G.y j.t j.b j.e
  z : Close G.sums (2*j.t) (2*j.b) j.e

variable {j : Cutoff} {G : Goal} (h : j.Local G) (hg : G.simple)

include h hg

theorem Local.x_bounds :
    before (j.t-j.l-j.e) G.x ≤ j.b-j.l ∧ before (j.t-j.l) G.x ≥ j.b-j.l ∧
    before (j.t+j.l-j.e) G.x ≤ j.b+j.l ∧ j.b+j.l ≤ before (j.t+j.l+j.e) G.x := by
  have hr := h.room
  have hb := h.below
  have hc := h.rank
  have hl := h.xLow
  have hh := h.xHigh
  have h₁ := (before_range (a := j.t-j.l-j.e) (b := j.t) hg.1 (by omega)).2
  have h₂ := (before_range (a := j.t-j.l) (b := j.t) hg.1 (by omega)).1
  have h₃ := (before_range (a := j.t) (b := j.t+j.l+j.e) hg.1 (by omega)).2
  have h₄ := (before_range (a := j.t) (b := j.t+j.l) hg.1 (by omega)).1
  have sub : G.x.filter (· < j.t+j.l-j.e) ⊆ G.x.filter (· < j.t+j.l) := by
    intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    have := of_decide_eq_true hp
    exact mem_filter.mpr ⟨hi,decide_eq_true (by omega)⟩
  have h₆ : before (j.t+j.l-j.e) G.x ≤ before (j.t+j.l) G.x :=
    (subperm_of_subset (hg.1.filter _) sub).length_le
  omega

theorem Local.bounds :
    j.b+j.l ≤ before (j.t+j.l+j.e) G.x ∧
    before (j.t-j.e) G.y ≤ j.b ∧ j.b ≤ before (j.t+j.e) G.y ∧
    before (2*j.t-j.e) G.sums ≤ 2*j.b ∧ 2*j.b ≤ before (2*j.t+j.e) G.sums := by
  have := h.room
  have hy := h.y.rank hg.2.1 (by omega)
  exact ⟨(h.x_bounds hg).2.2.2,hy.1,hy.2,h.z.rank hg.2.2.1 (by omega)⟩

theorem Local.sizes : j.b+j.l ≤ G.x.length ∧ j.b ≤ G.y.length ∧ 2*j.b ≤ G.sums.length := by
  obtain ⟨x,_,y,_,z⟩ := h.bounds hg
  exact ⟨x.trans (length_filter_le _ _),y.trans (length_filter_le _ _),
    z.trans (length_filter_le _ _)⟩

theorem Local.ranks (sorted : Sorted G) : Prefix (j.site G) := by
  obtain ⟨x,_,y,_,z⟩ := h.bounds hg
  obtain ⟨nx,ny,nz⟩ := h.sizes hg
  refine ⟨?_,?_,?_,hg.1.take,hg.2.1.take,hg.2.2.1.take,?_,?_,?_⟩
  · simp [site,Nat.min_eq_left nx]
  · simp [site,Nat.min_eq_left ny]
  · simp [site,Nat.min_eq_left nz]
  · exact fun a ha => (before_take sorted.x x a ha).le
  · exact fun a ha => (before_take sorted.y y a ha).le
  · exact fun a ha => (before_take sorted.z z a ha).le

theorem Local.last (sorted : Sorted G) : Last (j.site G) := by
  have p := h.ranks hg sorted
  have m : (j.site G).marks = (j.site G).x.drop (j.b-j.l) := rfl
  have hsize : (j.site G).marks.length = 2*j.l := by
    rw [m,length_drop,p.sizeX]
    change j.b+j.l-(j.b-j.l) = 2*j.l
    have := h.below
    omega
  have hr := h.room
  have hb := h.below
  obtain ⟨lo,hi,_,up⟩ := h.x_bounds hg
  refine ⟨hsize,p.distinctX.drop,drop_subset _ _,?_,?_⟩
  · intro a ha
    rw [hsize]
    have hu := before_take sorted.x up a (mem_of_mem_drop ha)
    have hd : a ∈ G.x.drop (j.b-j.l) := by
      change a ∈ (G.x.take (j.b+j.l)).drop (j.b-j.l) at ha
      rw [drop_take] at ha
      exact mem_of_mem_take ha
    have hl := before_drop sorted.x lo a hd
    change j.t-j.l ≤ a+j.e ∧ a < j.t-j.l+2*j.l+j.e
    omega
  · intro a ha he
    rw [m]
    have eq := take_append_drop (j.b-j.l) (j.site G).x
    rw [← eq] at ha
    rcases mem_append.mp ha with hs | ht
    · change a ∈ (G.x.take (j.b+j.l)).take (j.b-j.l) at hs
      rw [take_take,Nat.min_eq_left (show j.b-j.l ≤ j.b+j.l by omega)] at hs
      have := before_take sorted.x hi a hs
      change j.t ≤ a+j.l at he
      omega
    · exact ht

#print axioms Local.last

end Cutoff
end Cut.Opening.Prepare
