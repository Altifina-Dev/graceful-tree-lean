import Cut.JoinInputs
import Cut.Paths

/-!
The free paths in an opening. The local X coordinate is always on the
marked side, hence on global Y in the inner opening. This file converts
the path cover and its payments into actual walks in the two lists.
-/

namespace Cut.Join

open List Exchange G57

variable {k n₁ n₂ N A B T : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B} {s : Bool}

namespace Layout

variable (u)

def U (s : Bool) := if s then u.y₂ else u.x₁
def V (s : Bool) := if s then u.x₂ else u.y₁
def X (s : Bool) (x : ℕ) := if s then u.width + x else x
def Y (s : Bool) (y : ℕ) := if s then u.cut - y else N - y
def origin (s : Bool) := u.U s - (2*k-1)
def line (s : Bool) := draw (u.X s) (u.Y s)
def record (s : Bool) (q : Path) : Aux :=
  ⟨q.first - u.origin s,q.last - u.origin s,q.edges.length⟩

theorem enough (s : Bool) : 2*k-1 ≤ u.U s := by
  cases s
  · exact u.left
  · exact u.right

theorem rank (s : Bool) {i : ℕ} (hi : u.origin s ≤ i) :
    u.mark s (i - u.origin s) = u.X s i := by
  cases s <;> simp [mark,origin,U,X,outX,inY] at hi ⊢ <;> omega

end Layout

def payment (N : ℕ) (s : Bool) (z : ℕ) := if s then z+1 else N-z

theorem Layout.in_lists (u : Layout (2*k-1) N n₁ n₂ A B) (s : Bool) {x y : ℕ}
    (hx : x < u.U s) (hy : y < u.V s) :
    gap (u.X s x,u.Y s y) = payment N s (x+y) ∧
    missed u.cut (u.X s x,u.Y s y) = false := by
  have := u.dimensions
  cases s <;> simp [Layout.U,Layout.V,gap,missed,payment,Layout.X,Layout.Y,Layout.cut] at hx hy ⊢
  all_goals unfold Layout.width at *; omega

/-- Ranks, marks and edge payments already prescribed on one side,
before the free paths are added. -/
structure Used where
  x : List ℕ
  y : List ℕ
  marks : List ℕ
  edges : List Opening.Edge

def Used.labels (u : Layout (2*k-1) N n₁ n₂ A B) (s : Bool) (used : Used) :=
  used.x.map (u.X s) ++ used.y.map (u.Y s)

def Used.paid (N : ℕ) (s : Bool) (used : Used) :=
  (used.edges.map Opening.Edge.payment).map (payment N s)

structure Fills (u : Layout (2*k-1) N n₁ n₂ A B) (s : Bool) (T : ℕ)
    (used : Used) (ps : List Path) : Prop where
  xs : (ps.flatMap Path.xs ++ used.x).Perm (range (u.U s))
  ys : (ps.flatMap Path.ys ++ used.y).Perm (range (u.V s))
  paid : (ps.flatMap Path.sums ++ used.edges.map Opening.Edge.payment).Perm
    (range (u.U s + u.V s - k))
  marks : (ps.flatMap Opening.tips ++ used.marks).Perm (interval (u.origin s) (2*k-1))
  bound : ∀ q ∈ ps, 0 < q.edges.length ∧ q.edges.length ≤ T

namespace Fills

variable {used : Used} {ps : List Path} (h : Fills u s T used ps)
include h

theorem endpoints {q : Path} (hm : q ∈ ps) :
    u.origin s ≤ q.first ∧ u.origin s ≤ q.last := by
  have bound (z : ℕ) (hz : z ∈ Opening.tips q) : u.origin s ≤ z := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp (h.marks.subset (mem_append_left _
      (mem_flatMap.mpr ⟨q,hm,hz⟩)))
    omega
  exact ⟨bound _ (by simp [Opening.tips]),bound _ (by simp [Opening.tips])⟩

theorem walk {q : Path} (hm : q ∈ ps) :
    Walk (u.mark s (u.record s q).first) (u.mark s (u.record s q).last) (u.line s q) := by
  obtain ⟨hl,hr⟩ := h.endpoints hm
  simp only [Layout.record,u.rank _ hl,u.rank _ hr]
  exact draw_walk ..

theorem edge {q : Path} (hm : q ∈ ps) {e : Edge} (he : e ∈ q.edges) :
    gap (u.X s e.1,u.Y s e.2) = payment N s (e.1+e.2) ∧
    missed u.cut (u.X s e.1,u.Y s e.2) = false := by
  obtain ⟨hx,hy⟩ := edge_mem he
  exact u.in_lists s
    (mem_range.mp (h.xs.subset (mem_append_left _ (mem_flatMap.mpr ⟨q,hm,hx⟩))))
    (mem_range.mp (h.ys.subset (mem_append_left _ (mem_flatMap.mpr ⟨q,hm,hy⟩))))

theorem crossed {q : Path} (hm : q ∈ ps) :
    (u.line s q).filter (missed u.cut) = [] := by
  rw [← length_eq_zero_iff, Layout.line,draw_filter]
  apply length_eq_zero_iff.mpr
  apply filter_eq_nil_iff.mpr
  intro e he
  simp only [(h.edge hm he).2]
  decide

theorem line_gaps {q : Path} (hm : q ∈ ps) :
    (u.line s q).map gap = q.sums.map (payment N s) := by
  rw [Layout.line,draw_gap,Path.sums,map_map]
  exact map_congr_left (fun _ he => (h.edge hm he).1)

theorem line_points {q : Path} (hm : q ∈ ps) :
    ((u.line s q).map Prod.fst ++ [u.mark s (u.record s q).last]).Perm
      (q.xs.map (u.X s) ++ q.ys.map (u.Y s)) := by
  have he := h.walk hm
  unfold Walk at he
  rw [← he]
  simp only [Layout.record,u.rank _ (h.endpoints hm).1]
  rw [Path.xs_eq q,map_cons,cons_append]
  exact (draw_new _ _ _).cons _

end Fills

#print axioms Fills.line_gaps
#print axioms Fills.line_points

def offsets (u : Layout (2*k-1) N n₁ n₂ A B) (s : Bool) (used : Used) :=
  used.marks.map (· - u.origin s)

namespace Fills

variable {used : Used} {ps : List Path} (h : Fills u s T used ps)
include h

theorem relative :
    ((ps.map (u.record s)).flatMap Aux.marks ++ offsets u s used).Perm (range (2*k-1)) := by
  have he := h.marks.map (· - u.origin s)
  rw [map_append,interval,map_map,map_flatMap] at he
  rw [flatMap_map]
  refine Perm.trans (Perm.of_eq ?_) (he.trans (Perm.of_eq ?_))
  · rfl
  · simp [Function.comp_def]

/-- At every old marked rank the lookup of auxiliary paths is unchanged.
Every added path can be retrieved from the index of its first mark. -/
theorem extend (a : ℕ → List Edge) :
    ∃ b : ℕ → List Edge, (∀ i ∈ offsets u s used, b i = a i) ∧
      ∀ q ∈ ps, b (u.record s q).first = u.line s q := by
  have hs : ((ps.map (u.record s)).flatMap Aux.marks).Perm
      ((ps.map (u.record s)).map Aux.first ++ (ps.map (u.record s)).map Aux.last) := by
    rw [map_eq_flatMap (f := Aux.first),map_eq_flatMap (f := Aux.last)]
    exact (flatMap_append_perm _ (fun x : Aux => [x.first]) (fun x => [x.last])).symm
  have nd := ((hs.append_right _).symm.trans h.relative).symm.nodup nodup_range
  rw [map_map,append_assoc] at nd
  obtain ⟨hn,_,sep⟩ := nodup_append.mp nd
  have select (i : ℕ) : ∃ es, (i ∈ offsets u s used → es = a i) ∧
      ∀ q ∈ ps, (u.record s q).first = i → es = u.line s q := by
    by_cases hm : ∃ q ∈ ps, (u.record s q).first = i
    · obtain ⟨q,hq,rfl⟩ := hm
      refine ⟨u.line s q,?_,?_⟩
      · intro hi
        exact (sep _ (mem_map.mpr ⟨q,hq,rfl⟩) _ (mem_append_right _ hi) rfl).elim
      · intro w hw he
        exact congrArg (u.line s) (inj_on_of_nodup_map hn hq hw he.symm)
    · exact ⟨a i,fun _ => rfl,fun q hq he => (hm ⟨q,hq,he⟩).elim⟩
  exact ⟨fun i => Classical.choose (select i),fun i hi => (Classical.choose_spec
    (select i)).1 hi,fun q hq => (Classical.choose_spec (select _)).2 q hq rfl⟩

theorem all_gaps :
    (used.paid N s ++ (ps.flatMap (u.line s)).map gap).Perm
      ((range (u.U s + u.V s - k)).map (payment N s)) := by
  have hp := h.paid.map (payment N s)
  rw [map_append,map_flatMap] at hp
  rw [map_flatMap]
  exact perm_append_comm.trans (((Perm.of_eq
    (flatMap_congr (fun q hq => h.line_gaps hq))).append_right _).trans hp)

theorem all_points :
    (used.labels u s ++ ps.flatMap (fun q =>
      (u.line s q).map Prod.fst ++ [u.mark s (u.record s q).last])).Perm
      ((range (u.U s)).map (u.X s) ++ (range (u.V s)).map (u.Y s)) := by
  refine (Perm.append_left _ (Perm.flatMap_left _ (fun q hq => h.line_points hq))).trans ?_
  refine ((flatMap_append_perm _ _ _).symm.append_left _).trans ?_
  rw [← map_flatMap,← map_flatMap]
  refine Perm.trans ?_ ((h.xs.map (u.X s)).append (h.ys.map (u.Y s)))
  rw [Used.labels,map_append,map_append,perm_iff_count]
  intro i
  simp only [count_append]
  omega

end Fills

#print axioms Fills.extend
#print axioms Fills.all_gaps
#print axioms Fills.all_points

end Cut.Join
