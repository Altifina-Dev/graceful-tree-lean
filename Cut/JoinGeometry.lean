import Cut.JoinWalks

/-!
Geometry of the two extensions. The bridge replacing a prescribed meeting
is an oriented walk on the actual labels. It contains two extension paths
and the joining edge. All its edges cross the cut.
-/

namespace Cut.Join

open List Exchange

def draw (f g : ℕ → ℕ) : Path → List Edge
  | .stop _ => []
  | .step x y q => (f x,g y) :: (g y,f q.first) :: draw f g q

variable (f g : ℕ → ℕ) (q : Path)

theorem draw_walk : Walk (f q.first) (f q.last) (draw f g q) := by
  induction q with
  | stop => rfl
  | step x y q ih =>
    exact (Walk.one (f x) (g y)).append ((Walk.one (g y) (f q.first)).append ih)

theorem draw_length : (draw f g q).length = q.edges.length := by
  induction q <;> simp only [draw,Path.edges,length_cons, *]

theorem draw_new :
    ((draw f g q).map Prod.snd).Perm (q.after.map f ++ q.ys.map g) := by
  induction q with
  | stop => exact .rfl
  | step x y q ih =>
    simp only [draw,map_cons,Path.after,Path.ys]
    rw [Path.xs_eq q,map_cons,cons_append]
    exact ((ih.cons _).cons _).trans ((Perm.swap _ _ _).trans (perm_middle.symm.cons _))

theorem draw_gap :
    (draw f g q).map gap = q.edges.map (fun e => gap (f e.1,g e.2)) := by
  induction q with
  | stop => rfl
  | step x y q ih =>
    simp only [draw,Path.edges,map_cons,ih]
    rw [show gap (g y,f q.first) = gap (f q.first,g y) from gap_swap (f q.first,g y)]

theorem draw_filter (c : ℕ) :
    ((draw f g q).filter (missed c)).length =
      (q.edges.filter (fun e => missed c (f e.1,g e.2))).length := by
  induction q with
  | stop => rfl
  | step x y q ih =>
    simp only [draw,Path.edges,filter_cons]
    rw [show missed c (g y,f q.first) = missed c (f q.first,g y) from
      missed_swap c (f q.first,g y)]
    split <;> split <;> simp only [length_cons, ih]

theorem edge_mem {q : Path} {e : Edge} (he : e ∈ q.edges) : e.1 ∈ q.xs ∧ e.2 ∈ q.ys := by
  induction q with
  | stop => contradiction
  | step x y q ih =>
    rw [Path.edges,mem_cons,mem_cons] at he
    rw [Path.xs,Path.ys]
    rcases he with rfl | rfl | he
    · exact ⟨mem_cons_self ..,mem_cons_self ..⟩
    · exact ⟨mem_cons_of_mem _ (by rw [Path.xs_eq q]; exact mem_cons_self ..),mem_cons_self ..⟩
    · exact ⟨mem_cons_of_mem _ (ih he).1,mem_cons_of_mem _ (ih he).2⟩

theorem on_grid {p r d : ℕ} {ps : List Path} (h : Cover p r d ps)
    {e : Edge} (he : e ∈ ps.flatMap Path.edges) :
    e.1 < (d+1)*p ∧ e.2 < d*p := by
  obtain ⟨w, hw, he⟩ := mem_flatMap.mp he
  exact ⟨mem_range.mp (h.xs.subset (mem_flatMap.mpr ⟨w,hw,(edge_mem he).1⟩)),
    mem_range.mp (h.ys.subset (mem_flatMap.mpr ⟨w,hw,(edge_mem he).2⟩))⟩

theorem draw_all {p r d : ℕ} {ps : List Path} (h : Cover p r d ps) (c : ℕ) (pay : ℕ → ℕ)
    (formula : ∀ i j, i < (d+1)*p → j < d*p →
      gap (f i,g j) = pay (i+j) ∧ missed c (f i,g j) = false) :
    ((ps.flatMap (draw f g)).map gap) = (ps.flatMap Path.sums).map pay ∧
    ((ps.flatMap (draw f g)).filter (missed c)).length = 0 := by
  constructor
  · have eq : (ps.flatMap Path.sums) = (ps.flatMap Path.edges).map (fun e => e.1 + e.2) := by
      rw [map_flatMap]; rfl
    rw [eq,map_map,map_flatMap]
    simp only [map_flatMap,draw_gap]
    apply flatMap_congr
    intro w hw
    apply map_congr_left
    intro e he
    have hg := on_grid h (mem_flatMap.mpr ⟨w,hw,he⟩)
    exact (formula _ _ hg.1 hg.2).1
  · rw [filter_flatMap]
    apply length_eq_zero_iff.mpr
    apply flatMap_eq_nil_iff.mpr
    intro w hw
    rw [← length_eq_zero_iff,draw_filter]
    apply length_eq_zero_iff.mpr
    apply filter_eq_nil_iff.mpr
    intro e he
    have hg := on_grid h (mem_flatMap.mpr ⟨w,hw,he⟩)
    simp only [(formula _ _ hg.1 hg.2).2]
    decide

theorem draw_inventory {p r d : ℕ} {ps : List Path} (h : Cover p r d ps) :
    ((ps.flatMap (draw f g)).map Prod.snd).Perm
      ((interval p (d*p)).map f ++ (range (d*p)).map g) := by
  rw [map_flatMap]
  refine Perm.trans (Perm.flatMap_left _ (fun w _ => draw_new f g w)) ?_
  refine (flatMap_append_perm _ _ _).symm.trans ?_
  rw [← map_flatMap,← map_flatMap]
  exact (h.new_xs.map _).append (h.ys.map _)

/-- Both original openings are indexed from their own ends. -/
structure Layout (p N n₁ n₂ A B : ℕ) where
  x₁ : ℕ
  y₁ : ℕ
  x₂ : ℕ
  y₂ : ℕ
  outer : x₁ + y₁ = n₁
  inner : x₂ + y₂ = n₂
  left : p ≤ x₁
  right : p ≤ y₂
  size : n₁ + 2*A*p + (n₂ + 2*B*p) = N+1
  positive : 0 < p

namespace Layout

variable {p N n₁ n₂ A B : ℕ} (u : Layout p N n₁ n₂ A B)

def width := u.x₁ + A*p + (u.x₂ + B*p)
def cut := u.width - 1
def outX (i : ℕ) := u.x₁ - p + i
def outY (i : ℕ) := N - (u.y₁ + i)
def inY (i : ℕ) := u.width + (u.y₂ - p + i)
def inX (i : ℕ) := u.width - 1 - (u.x₂ + i)

theorem dimensions : u.width + u.y₁ + u.y₂ + A*p + B*p = N + 1 := by
  have := u.outer
  have := u.inner
  have h := u.size
  rw [Nat.mul_assoc 2 A, Nat.mul_assoc 2 B] at h
  unfold width
  omega

theorem cut_lt : u.cut < N := by
  have := u.left
  have := u.right
  have := u.positive
  have := u.dimensions
  unfold cut width at *
  omega

theorem outer_edge (i j : ℕ) (hi : i < (A+1)*p) (hj : j < A*p) :
    gap (u.outX i,u.outY j) = N - (n₁ - p + (i+j)) ∧
    missed u.cut (u.outX i,u.outY j) = false := by
  have := u.outer
  have := u.left
  have := u.dimensions
  rw [Nat.succ_mul] at hi
  simp only [gap,missed,cut,outX,outY,decide_eq_false_iff_not]
  unfold width at *
  omega

theorem inner_edge (i j : ℕ) (_hi : i < (B+1)*p) (hj : j < B*p) :
    gap (u.inY i,u.inX j) = (n₂ - p + (i+j)) + 1 ∧
    missed u.cut (u.inY i,u.inX j) = false := by
  have := u.inner
  have := u.right
  simp only [gap,missed,cut,inY,inX,decide_eq_false_iff_not]
  unfold width
  omega

def edge (i j : ℕ) := (u.outX (A*p+i),u.inY (B*p+reverseIndex p j))

theorem meet_edge (i j : ℕ) (hi : i < p) (hj : j < p) :
    gap (u.edge i j) = N - (n₁ + 2*A*p - p + i + j) ∧ missed u.cut (u.edge i j) = false := by
  have := u.outer
  have := u.left
  have := u.right
  have := u.dimensions
  simp only [edge,gap,missed,cut,outX,inY,decide_eq_false_iff_not,reverseIndex,Nat.mul_assoc]
  unfold width at *
  omega

end Layout

#print axioms draw_all
#print axioms Layout.meet_edge

namespace Layout

variable {p N n₁ n₂ A B : ℕ} (u : Layout p N n₁ n₂ A B)

def newOuter := (interval p (A*p)).map u.outX ++ (range (A*p)).map u.outY

def newInner := (interval p (B*p)).map u.inY ++ (range (B*p)).map u.inX

def oldLabels := range u.x₁ ++ (range u.y₁).map (N - ·) ++
  (range u.x₂).map (u.cut - ·) ++ interval u.width u.y₂

private theorem flip {m n : ℕ} (h : m ≤ n) :
    ((range m).map (reverseIndex n)).Perm (interval (n - m) m) := by
  refine Perm.trans (Perm.of_eq ?_) ((reverse_perm m).map (n - m + ·))
  rw [map_map]
  apply map_congr_left
  intro i hi
  rw [mem_range] at hi
  simp only [Function.comp_def, reverseIndex]
  omega

/-- The old labels and the four fresh blocks together give each label
from zero through N exactly once. -/
theorem labels : (u.oldLabels ++ (u.newOuter ++ u.newInner)).Perm (range (N+1)) := by
  have ha := u.left
  have hb := u.right
  have hd := u.dimensions
  have h₁ : range u.x₁ ++ (interval p (A*p)).map u.outX = range (u.x₁ + A*p) := by
    rw [range_add,interval,map_map]
    congr 1
    apply map_congr_left
    intro i _
    simp only [Function.comp_def,outX]
    omega
  have h₂ : (range u.y₁).map (N - ·) ++ (range (A*p)).map u.outY =
      (range (u.y₁+A*p)).map (N - ·) := by
    rw [range_add,map_append,map_map]
    rfl
  have h₃ : (range u.x₂).map (u.cut - ·) ++ (range (B*p)).map u.inX =
      (range (u.x₂+B*p)).map (reverseIndex u.width) := by
    rw [range_add,map_append,map_map]
    rfl
  have h₄ : interval u.width u.y₂ ++ (interval p (B*p)).map u.inY =
      interval u.width (u.y₂+B*p) := by
    rw [← interval_join]
    congr 1
    rw [interval,map_map,interval]
    apply map_congr_left
    intro i _
    simp only [Function.comp_def,inY]
    omega
  have h₅ : (u.x₂+B*p) ≤ u.width := by unfold width; omega
  have h₆ : u.width - (u.x₂+B*p) = u.x₁ + A*p := by unfold width; omega
  have h₇ : N + 1 - (u.y₁+A*p) = u.width + (u.y₂+B*p) := by omega
  let l := range u.x₁ ++ (interval p (A*p)).map u.outX
  let r := (range u.x₂).map (u.cut - ·) ++ (range (B*p)).map u.inX
  let s := interval u.width u.y₂ ++ (interval p (B*p)).map u.inY
  let t := (range u.y₁).map (N - ·) ++ (range (A*p)).map u.outY
  have hr : r.Perm (interval (u.x₁+A*p) (u.x₂+B*p)) := by
    unfold r
    rw [h₃,← h₆]
    exact flip h₅
  have ht : t.Perm (interval (u.width + (u.y₂+B*p)) (u.y₁+A*p)) := by
    unfold t
    rw [h₂,← h₇]
    exact flip (n := N+1) (by omega)
  have he : (u.oldLabels ++ (u.newOuter ++ u.newInner)).Perm ((l ++ r) ++ (s ++ t)) := by
    rw [perm_iff_count]
    intro i
    simp only [l,r,s,t,oldLabels,newOuter,newInner,count_append]
    omega
  refine he.trans (((Perm.of_eq h₁).append hr).append ((Perm.of_eq h₄).append ht) |>.trans
    (Perm.of_eq ?_))
  rw [interval_join,interval,← range_add, show u.x₁ + A*p + (u.x₂ + B*p) = u.width from rfl,
    interval, ← range_add, show u.width + (u.y₂+B*p + (u.y₁+A*p)) = N+1 by omega]

/-- An oriented bridge from an old outer mark to its prescribed old
inner mate. The inner path runs backwards on this traversal. -/
def bridge (i j : ℕ) (q w : Path) :=
  draw u.outX u.outY q ++ [u.edge i j] ++ reflect (draw u.inY u.inX w)

def interior (q w : Path) :=
  (draw u.outX u.outY q).map Prod.snd ++ ((draw u.inY u.inX w).map Prod.snd).reverse

theorem bridge_walk {i j : ℕ} {q w : Path} (hq : q.last = A*p+i)
    (hw : w.last = B*p+reverseIndex p j) :
    Walk (u.outX q.first) (u.inY w.first) (u.bridge i j q w) ∧
    (u.bridge i j q w).map Prod.fst = u.outX q.first :: u.interior q w := by
  have ho := draw_walk u.outX u.outY q
  have hi := draw_walk u.inY u.inX w
  rw [hq] at ho
  rw [hw] at hi
  refine ⟨(ho.append (Walk.one _ _)).append hi.reflect,?_⟩
  rw [bridge,map_append,map_append,map_singleton,edge]
  dsimp only
  rw [← ho]
  simp only [interior,reflect,map_map,Function.comp_def,Prod.fst_swap,map_reverse,cons_append]

theorem bridge_length (i j : ℕ) (q w : Path) :
    (u.bridge i j q w).length = q.edges.length + w.edges.length + 1 := by
  simp only [bridge,reflect,length_append,length_map,length_reverse,length_singleton,draw_length]
  omega

end Layout

#print axioms Layout.labels
#print axioms Layout.bridge_walk

end Cut.Join
