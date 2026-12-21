import Cut.JoinFree

/-!
Extending the prescribed pieces of the openings by their free path
covers. The input specifies only the original pieces and the paths
whose geometry has already been fixed.
-/

namespace Cut.Join

open List Exchange G57

variable {m k n₁ n₂ N A B K D h r : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B}
    {cs : List Link} {xs ys : List Aux} {L : ChainLengths m} {p : SkeletonShape m}
    {stem aux : Paths} {tip : Option (Fin m) → ℕ} {short : List (Fin m)}
    {name : ℕ → Fin m} {w : Fin m → List Edge} {o i : Used} {ps qs : List Path}

structure Prescribed (u : Layout (2*k-1) N n₁ n₂ A B) (o i : Used)
    (L : ChainLengths m) (p : SkeletonShape m) (K D h r : ℕ)
    (cs : List Link) (xs ys : List Aux)
    (tip : Option (Fin m) → ℕ) (short : List (Fin m)) (name : ℕ → Fin m)
    (w : Fin m → List Edge) (stem aux : Paths) : Prop where
  split : (short ++ (range cs.length).map name).Perm (finRange m)
  size : ∀ t ∈ short, (w t).length = L.len t
  walk : ∀ t ∈ short, Walk (tip (some t)) (tip (p t)) (w t)
  target : ∀ j < cs.length, (item cs j).target = L.len (name j)
  forest : Forest u stem aux cs xs ys (fun j => tip (some (name j))) (fun j => tip (p (name j)))
  labels : (tip none :: ((short.flatMap w).map Prod.fst ++ oldPoints u stem aux cs xs ys)).Perm
    (o.labels u false ++ i.labels u true)
  paid : ((short.flatMap w ++ oldEdges stem aux cs xs ys).map gap).Perm
    (o.paid N false ++ i.paid N true)
  exceptions : ((short.flatMap w ++ oldEdges stem aux cs xs ys).filter (missed u.cut)).length = r
  outer : (available cs xs false).Perm (offsets u false o)
  inner : (available cs ys true).Perm (offsets u true i)
  colors : ∀ j < cs.length, L.len (name j) % 2 =
    (shade u.cut (tip (some (name j))) + shade u.cut (tip (p (name j)))) % 2
  crossing : ∀ c ∈ cs, (stemEdges stem c).filter (missed u.cut) = []
  outPaths : ∀ x ∈ xs, (piece aux (false,x)).filter (missed u.cut) = []
  long : ∀ c ∈ cs, K*h ≤ c.target
  incidences : ∀ c ∈ cs, c.left.value ≤ D*h ∧ c.right.value ≤ D*h
  paths : ∀ x ∈ xs ++ ys, 0 < x.value ∧ x.value ≤ D*h

def added (u : Layout (2*k-1) N n₁ n₂ A B) (s : Bool) (ps : List Path) :=
  ps.map (u.record s)

def addedPoints (u : Layout (2*k-1) N n₁ n₂ A B) (s : Bool) (ps : List Path) :=
  ps.flatMap (fun q => (u.line s q).map Prod.fst ++ [u.mark s (u.record s q).last])

structure Extension (u : Layout (2*k-1) N n₁ n₂ A B) (xs ys : List Aux)
    (ps qs : List Path) (aux b : Paths) : Prop where
  old : ∀ z ∈ stock xs ys, piece b z = piece aux z
  outer : ∀ q ∈ ps, b false (u.record false q).first = u.line false q
  inner : ∀ q ∈ qs, b true (u.record true q).first = u.line true q

theorem Prescribed.extension
    (pre : Prescribed u o i L p K D h r cs xs ys tip short name w stem aux)
    (ho : Fills u false (D*h) o ps) (hi : Fills u true (D*h) i qs) :
    ∃ b, Extension u xs ys ps qs aux b := by
  obtain ⟨a,ha,oa⟩ := ho.extend (aux false)
  obtain ⟨b,hb,ib⟩ := hi.extend (aux true)
  refine ⟨fun s => if s then b else a,?_,oa,ib⟩
  intro z hz
  rcases mem_append.mp hz with hx | hy
  · obtain ⟨x,hm,rfl⟩ := mem_map.mp hx
    exact ha _ (pre.outer.subset (mem_append_right _ (mem_flatMap.mpr
      ⟨x,hm,by simp [Aux.marks]⟩)))
  · obtain ⟨y,hm,rfl⟩ := mem_map.mp hy
    exact hb _ (pre.inner.subset (mem_append_right _ (mem_flatMap.mpr
      ⟨y,hm,by simp [Aux.marks]⟩)))

namespace Extension

variable {b : Paths} (ex : Extension u xs ys ps qs aux b)

private theorem combine {α : Type} (read : Paths → Stop → List α)
    (unchanged : ∀ z ∈ stock xs ys, read b z = read aux z)
    (new : Bool → Path → List α)
    (outer : ∀ q ∈ ps, read b (false,u.record false q) = new false q)
    (inner : ∀ q ∈ qs, read b (true,u.record true q) = new true q) :
    ((stock (xs ++ added u false ps) (ys ++ added u true qs)).flatMap (read b)).Perm
      ((stock xs ys).flatMap (read aux) ++ (ps.flatMap (new false) ++ qs.flatMap (new true))) := by
  have he := flatMap_congr unchanged
  have ha := flatMap_congr outer
  have hb := flatMap_congr inner
  rw [← he,← ha,← hb]
  simp only [stock,tagged,added,map_append,flatMap_append,flatMap_map,append_assoc]
  exact (perm_append_comm_assoc _ _ _).append_left _

include ex

theorem edges :
    (oldEdges stem b cs (xs ++ added u false ps) (ys ++ added u true qs)).Perm
      (oldEdges stem aux cs xs ys ++ (ps.flatMap (u.line false) ++ qs.flatMap (u.line true))) := by
  rw [oldEdges,oldEdges,append_assoc]
  exact (combine piece ex.old u.line ex.outer ex.inner).append_left _

theorem labels :
    (oldPoints u stem b cs (xs ++ added u false ps) (ys ++ added u true qs)).Perm
      (oldPoints u stem aux cs xs ys ++ (addedPoints u false ps ++ addedPoints u true qs)) := by
  rw [oldPoints,oldPoints,append_assoc]
  apply Perm.append_left
  refine combine (points u) ?_ (fun s q =>
    (u.line s q).map Prod.fst ++ [u.mark s (u.record s q).last]) ?_ ?_
  · intro z hz
    rw [points,points,ex.old z hz]
  · intro q hq
    simp only [points,piece,ex.outer q hq]
  · intro q hq
    simp only [points,piece,ex.inner q hq]

end Extension

#print axioms Prescribed.extension
#print axioms Extension.labels

private theorem combine_lists {a b c d x y : List ℕ}
    (h₁ : (a ++ c).Perm x) (h₂ : (b ++ d).Perm y) :
    (a ++ b ++ (c ++ d)).Perm (x ++ y) := by
  refine Perm.trans ?_ (h₁.append h₂)
  simp only [append_assoc]
  exact (perm_append_comm_assoc _ _ _).append_left _

theorem Fills.all_crossed {s : Bool} (hf : Fills u s (D*h) o ps) :
    ((ps.flatMap (u.line s)).filter (missed u.cut)) = [] := by
  rw [filter_flatMap]
  exact flatMap_eq_nil_iff.mpr (fun _ hm => hf.crossed hm)

theorem Fills.available_marks {s : Bool} (hf : Fills u s (D*h) o ps)
    (hm : (available cs xs s).Perm (offsets u s o)) :
    (available cs (xs ++ added u s ps) s).Perm (range (2*k-1)) := by
  rw [available,flatMap_append,← append_assoc]
  exact (hm.append_right _).trans (perm_append_comm.trans hf.relative)

namespace Prescribed

variable {b : Paths}
    (pre : Prescribed u o i L p K D h r cs xs ys tip short name w stem aux)
    (ho : Fills u false (D*h) o ps) (hi : Fills u true (D*h) i qs)
    (ex : Extension u xs ys ps qs aux b)
include pre ho hi ex

theorem forest_filled :
    Forest u stem b cs (xs ++ added u false ps) (ys ++ added u true qs)
      (fun j => tip (some (name j))) (fun j => tip (p (name j))) := by
  refine ⟨pre.forest.left,pre.forest.right,?_⟩
  have preserve (z : Stop) (hz : z ∈ stock xs ys) : original u b z := by
    rw [original,ex.old z hz]
    exact pre.forest.paths z hz
  intro z hz
  rcases mem_append.mp hz with hx | hy
  · obtain ⟨x,hm,rfl⟩ := mem_map.mp hx
    rcases mem_append.mp hm with hx | hx
    · exact preserve _ (mem_append_left _ (mem_map.mpr ⟨x,hx,rfl⟩))
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hx
    simp only [original,piece,ex.outer q hq]
    exact ⟨ho.walk hq,draw_length _ _ _⟩
  · obtain ⟨y,hm,rfl⟩ := mem_map.mp hy
    rcases mem_append.mp hm with hy | hy
    · exact preserve _ (mem_append_right _ (mem_map.mpr ⟨y,hy,rfl⟩))
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hy
    simp only [original,piece,ex.inner q hq]
    exact ⟨hi.walk hq,draw_length _ _ _⟩

theorem conditions :
    Conditions u L p K D h cs (xs ++ added u false ps) (ys ++ added u true qs) tip name stem b := by
  refine ⟨ho.available_marks pre.outer,hi.available_marks pre.inner,pre.colors,pre.crossing,
    ?_,pre.long,pre.incidences,?_⟩
  · intro x hx
    rcases mem_append.mp hx with hx | hx
    · rw [ex.old _ (mem_append_left _ (mem_map.mpr ⟨x,hx,rfl⟩))]
      exact pre.outPaths x hx
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hx
    simp only [piece,ex.outer q hq,ho.crossed hq]
  · intro t ht
    rcases mem_append.mp ht with hx | hy
    · rcases mem_append.mp hx with hx | hx
      · exact pre.paths _ (mem_append_left _ hx)
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hx
      exact ho.bound q hq
    · rcases mem_append.mp hy with hy | hy
      · exact pre.paths _ (mem_append_right _ hy)
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hy
      exact hi.bound q hq

theorem openings :
    Openings u (range (n₁-k)) (range (n₂-k)) L p r cs (xs ++ added u false ps)
      (ys ++ added u true qs) tip short name w stem b := by
  refine ⟨pre.split,pre.size,pre.walk,pre.target,pre.forest_filled ho hi ex,?_,?_,?_⟩
  · refine ((ex.labels.append_left _).cons _).trans ?_
    rw [← append_assoc,← cons_append]
    refine (pre.labels.append_right _).trans ((combine_lists ho.all_points hi.all_points).trans ?_)
    change ((range u.x₁).map id ++ (range u.y₁).map (N - ·) ++
      (interval u.width u.y₂ ++ (range u.x₂).map (u.cut - ·))).Perm u.oldLabels
    rw [map_id,Layout.oldLabels,perm_iff_count]
    intro n
    simp only [count_append]
    omega
  · refine ((ex.edges.append_left _).map _).trans ?_
    rw [← append_assoc,map_append]
    refine (pre.paid.append_right _).trans ?_
    rw [map_append]
    have h₁ := ho.all_gaps
    have h₂ := hi.all_gaps
    simp only [Layout.U,Layout.V,Bool.false_eq_true,if_true,if_false,u.outer,
      Nat.add_comm u.y₂ u.x₂,u.inner] at h₁ h₂
    exact combine_lists h₁ h₂
  · rw [((ex.edges.append_left _).filter _).length_eq,← append_assoc,filter_append,
      filter_append (l₁ := ps.flatMap (u.line false)),ho.all_crossed,hi.all_crossed,
      append_nil,append_nil]
    exact pre.exceptions

end Prescribed

#print axioms Prescribed.conditions
#print axioms Prescribed.openings

end Cut.Join
