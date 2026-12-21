import Cut.WidthLists
import Cut.JoinStemAux

/-!
Select precisely the exceptional edges from the two actual lists of
payments. This identifies the correction total used by the moment
and the exceptional ranks used by the hinge bound.
-/

namespace Cut.Join.Grid.Width

open Finset G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    (d : I.Placement W Q)

theorem paths : PathsAt d := by
  refine ⟨d.legal_steps,fun _ hi => d.directed_vertices hi,?_,
    fun _ hj b => d.twig_vertices hj b,fun _ hi => d.aux_vertices hi⟩
  intro i hi h
  have := (d.directed_spec hi).2
  rw [h,List.length_nil] at this
  have := L.pos i
  omega

def unusual : Opening.Edge → Bool
  | .cross _ _ => false
  | .exception _ _ => true

def exceptions (s : Bool) (xs : List Step) :=
  (((xs.filter (fun e => e.1.side == s)).map paidEdge).filter unusual)

theorem except_add (s : Bool) (xs ys : List Step) :
    exceptions s (xs ++ ys) = exceptions s xs ++ exceptions s ys := by
  simp only [exceptions,List.filter_append,List.map_append]

theorem except_empty (s : Bool) {xs : List Step} (ok : ∀ e ∈ xs, crossing e) :
    exceptions s xs = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  have hn := (ok _ (List.mem_filter.mp he).1).2
  rw [paidEdge,if_neg hn]
  split <;> simp [unusual]

theorem except_aux (s : Bool) {i : Fin m} (hi : i ∈ I.extras) :
    exceptions s (d.auxSteps i) =
      if s then [asEdge (b₀ I.d I.l) (I.ex i)] else [] := by
  rw [Initial.Placement.auxSteps,except_add,except_add,
    except_empty _ (d.extra_route hi false).rev.cross,except_empty _ (d.extra_route hi true).cross,
    List.nil_append,List.append_nil]
  cases s
  · rfl
  · change [paidEdge (I.special i false,I.special i true)].filter unusual = _
    rw [I.special_paid hi]
    rfl

theorem except_list (s : Bool) :
    (((d.used s).edges.filter unusual)).Perm
      (if s then I.es.map (asEdge (b₀ I.d I.l)) else []) := by
  change (exceptions s d.steps).Perm _
  rw [Initial.Placement.steps]
  rw [except_add,except_add]
  have shorts : ∀ e ∈ I.short.flatMap d.directed, crossing e := by
    intro e he
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
    exact (d.directed_spec hi).1.cross _ he
  have twigs : ∀ e ∈ (List.range I.n).flatMap (fun j => d.twigSteps j false ++ d.twigSteps j true),
      crossing e := by
    intro e he
    obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp he
    exact (List.mem_append.mp he).elim ((d.twig_route (List.mem_range.mp hj) false).cross e)
      ((d.twig_route (List.mem_range.mp hj) true).cross e)
  rw [except_empty _ shorts,except_empty _ twigs,List.nil_append,List.nil_append]
  have eq (xs : List (Fin m)) (h : xs ⊆ I.extras) :
      exceptions s (xs.flatMap d.auxSteps) =
        if s then (xs.map I.ex).map (asEdge (b₀ I.d I.l)) else [] := by
    induction xs with
    | nil => cases s <;> rfl
    | cons i xs ih =>
      rw [List.flatMap_cons,except_add,except_aux d s (h (List.mem_cons_self ..)),
        ih (fun _ hx => h (List.mem_cons_of_mem _ hx))]
      cases s <;> rfl
  rw [eq _ (List.Subset.refl _)]
  cases s
  · exact List.Perm.refl _
  · exact I.extras_perm.map _

#print axioms paths
#print axioms except_list

theorem number_eq (xs : List Opening.Edge) : numSpecial xs = (xs.filter unusual).length := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    unfold numSpecial at ih ⊢
    cases e <;> simp [unusual,special,ih,Nat.add_comm]

theorem corrections_eq (xs : List Opening.Edge) :
    (xs.map Opening.Edge.correction).sum =
      ((xs.filter unusual).map Opening.Edge.correction).sum := by
  induction xs with
  | nil => rfl
  | cons e xs ih => cases e <;> simp [unusual,Opening.Edge.correction,ih]

theorem count_special (s : Bool) : numSpecial (d.used s).edges ≤ m := by
  rw [number_eq,(except_list d s).length_eq]
  cases s <;> simp [I.exception_count,I.inner.copies.small]

theorem outer_cross : ∀ e ∈ (d.used false).edges, e.correction = 0 := by
  have he := except_list d false
  intro e h
  cases e with
  | cross _ _ => rfl
  | exception x j =>
    have : Opening.Edge.exception x j ∈ [] :=
      he.subset (List.mem_filter.mpr ⟨h,rfl⟩)
    contradiction

theorem exact_moment (s : Bool) :
    2*(moment I.side I.parent s (I.rank s) +
      ((d.used s).edges.map Opening.Edge.correction).sum) =
      2*(I.k:ℤ)*(I.k-1)+imbalance I.side I.color I.parent s *
        (imbalance I.side I.color I.parent s-1) := by
  rw [corrections_eq,((except_list d s).map Opening.Edge.correction).sum_eq]
  cases s
  · simp only [Bool.false_eq_true,if_false,List.map_nil,List.sum_nil,Nat.cast_zero,add_zero]
    exact I.outer
  · exact I.inner.exactSum

theorem exact_weight (s : Bool) :
    2*(Opening.weight (d.used s).x (d.used s).y (d.used s).marks (d.used s).edges +
      ((d.used s).edges.map Opening.Edge.correction).sum) =
      2*(I.k:ℤ)*(I.k-1)+imbalance I.side I.color I.parent s *
        (imbalance I.side I.color I.parent s-1) := by
  rw [((paths d).degree s).moment_eq]
  exact exact_moment d s

#print axioms count_special
#print axioms exact_weight

end Cut.Join.Grid.Width
