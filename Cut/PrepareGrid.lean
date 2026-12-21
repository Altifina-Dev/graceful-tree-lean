import Cut.PrepareCut

/-!
From a sequence of scalar cutoffs to the entire sequence of direct
layers. All list data are taken from the fixed sorted free lists.
-/

namespace Cut.Opening.Prepare
open List Exchange

private theorem outside {xs : List ℕ} (h : xs.Pairwise (· < ·)) {t n : ℕ}
    (hn : before t xs ≤ n) : ∀ a ∈ xs, a ∉ xs.take n → t ≤ a := by
  intro i hi he
  rw [← take_append_drop n xs] at hi
  exact before_drop h hn i ((mem_append.mp hi).resolve_left he)

namespace Cutoff
variable {G : Goal} {i j : Cutoff} {B D N r q : ℕ}

theorem Local.inside (h : j.Local G) (hg : G.simple) (sorted : Sorted G)
    (sc : ∃ n c, Scale (widthAt j.t G.x G.y G.sums) j.w n j.a c j.e j.t 0 ∧
      j.l+c = j.w) : Interior G (j.site G) := by
  obtain ⟨_,ly,_,lz,_⟩ := h.bounds hg
  have rank := h.rank
  refine ⟨h.ranks hg sorted,h.last hg sorted,?_,take_subset _ _,take_subset _ _,take_subset _ _,
    outside sorted.x (show before j.t G.x ≤ j.b+j.l by omega),?_,?_,sc⟩
  · change before j.t (G.x.take (j.b+j.l)) = j.b
    rw [before_prefix sorted.x (by omega),rank]
  · intro a ha hn
    have := outside sorted.y ly a ha hn
    change j.t ≤ a+j.e
    omega
  · intro a ha hn
    have := outside sorted.z lz a ha hn
    change 2*j.t ≤ a+j.e
    omega

theorem Local.between (h : i.Local G) (hg : G.simple) (sorted : Sorted G)
    (gap : Gap B D N r q (i.site G) (j.site G)) :
    ∃ x y z, Between (i.site G) (j.site G) x y z := by
  have step : j.b = i.b+2*i.w+q+(i.l-j.l) := gap.count
  have ax : i.b+i.l ≤ j.b+j.l := by omega
  have ay : i.b ≤ j.b := by omega
  have az : 2*i.b ≤ 2*j.b := by omega
  have lx := (h.x_bounds hg).2.2.1
  obtain ⟨_,ly,_,lz,_⟩ := h.bounds hg
  refine ⟨(G.x.drop (i.b+i.l)).take (j.b+j.l-(i.b+i.l)),
    (G.y.drop i.b).take (j.b-i.b),(G.sums.drop (2*i.b)).take (2*j.b-2*i.b),
    ?_,?_,?_,?_,?_,?_⟩
  · simp only [site,← take_add, Nat.add_sub_of_le ax]
  · simp only [site,← take_add, Nat.add_sub_of_le ay]
  · simp only [site,← take_add, Nat.add_sub_of_le az]
  · intro a ha
    have := before_drop sorted.x lx a (mem_of_mem_take ha)
    change i.t+i.l ≤ a+i.e
    omega
  · intro a ha
    have := before_drop sorted.y ly a (mem_of_mem_take ha)
    change i.t ≤ a+i.e
    omega
  · intro a ha
    have := before_drop sorted.z lz a (mem_of_mem_take ha)
    change 2*i.t ≤ a+i.e
    omega

structure Finish (j : Cutoff) (G : Goal) : Prop where
  localBounds : j.Local G
  x : G.x.length = j.b+j.l
  y : G.y.length = j.b
  z : G.sums.length = 2*j.b
  marks : (G.x.drop (j.b-j.l)).Perm G.marks

theorem Finish.last (h : j.Finish G) (hg : G.simple) (sorted : Sorted G) :
    End G (j.site G) := by
  refine ⟨h.localBounds.ranks hg sorted,h.localBounds.last hg sorted,?_,?_,?_,?_⟩
  · exact Perm.of_eq (take_of_length_le h.x.le)
  · exact Perm.of_eq (take_of_length_le h.y.le)
  · exact Perm.of_eq (take_of_length_le h.z.le)
  · simp only [site,take_of_length_le h.x.le]
    exact h.marks

end Cutoff

def Grid (B D N : ℕ) (G : Goal) (last : Cutoff) : List Cutoff → Cutoff → Prop
  | [], i => last.Finish G ∧ ∃ r q, Gap B D N r q (i.site G) (last.site G)
  | j :: js, i => j.Local G ∧
      (∃ n c, Scale (widthAt j.t G.x G.y G.sums) j.w n j.a c j.e j.t 0 ∧ j.l+c = j.w) ∧
      (∃ r q, Gap B D N r q (i.site G) (j.site G) ∧ 20*j.a ≤ q ∧ 8*r ≤ j.a) ∧
      Grid B D N G last js j

theorem Grid.track {B D N : ℕ} {G : Goal} {i last : Cutoff} {js : List Cutoff}
    (h : Grid B D N G last js i) (hg : G.simple) (sorted : Sorted G) (hi : i.Local G) :
    Track B D N G (last.site G) (js.map (·.site G)) (i.site G) := by
  induction js generalizing i with
  | nil =>
    rw [Grid] at h
    obtain ⟨he,r,q,gap⟩ := h
    obtain ⟨x,y,z,between⟩ := hi.between hg sorted gap
    rw [map_nil,Track]
    exact ⟨he.last hg sorted,r,q,x,y,z,gap,between⟩
  | cons j js ih =>
    rw [Grid] at h
    obtain ⟨hl,sc,⟨r,q,gap,small,large⟩,next⟩ := h
    obtain ⟨x,y,z,between⟩ := hi.between hg sorted gap
    rw [map_cons,Track]
    exact ⟨hl.inside hg sorted sc,⟨r,q,x,y,z,gap,between,small,large⟩,ih next hl⟩

#print axioms Grid.track

end Cut.Opening.Prepare
