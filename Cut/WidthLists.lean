import Cut.WidthAggregate

/-!
The two prescribed lists contain the endpoints of every crossing step.
This supplies the list membership used by the signed prefix test.
-/

namespace Cut.Join.Grid.Width

open Finset G57

variable {m K J B E h g N W Q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    {d : I.Placement W Q}

theorem continuous.both {x y : Vertex} {xs : List Step} {e : Step}
    (h : continuous xs x y) (he : e ∈ xs) :
    e.1 ∈ xs.map Prod.fst ++ [y] ∧ e.2 ∈ xs.map Prod.fst ++ [y] := by
  refine ⟨List.mem_append_left _ (List.mem_map_of_mem he),?_⟩
  rw [h]
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem he)

theorem principal_in (d : I.Placement W Q) (x : Principal m) : I.principal x ∈ d.points := by
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  cases x with
  | none => exact List.mem_cons_self ..
  | some i => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange i))

variable (a : PathsAt d)
include a

theorem PathsAt.points {e : Step} (he : e ∈ d.steps) : e.1 ∈ d.points ∧ e.2 ∈ d.points := by
  rcases List.mem_append.mp he with hi | hi
  · obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hi
    have hh := a.short i hi
    have sub : (d.directed i).map Prod.fst ++ [I.principal (p i)] ⊆ d.points := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have hb : (d.directed i).map Prod.fst =
            I.principal (some i) :: ((d.directed i).map Prod.fst).tail := by
          have ne := a.nonempty _ hi
          unfold continuous at hh
          cases h' : d.directed i with
          | nil => contradiction
          | cons e es =>
            rw [h',List.map_cons,List.cons_append] at hh
            rw [List.map_cons,List.tail_cons,(List.cons.inj hh).1]
        rw [hb] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact principal_in d _
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨i,hi,hx⟩)))
      · rw [List.mem_singleton.mp hx]
        exact principal_in d _
    exact (hh.both he).imp (fun h => sub h) (fun h => sub h)
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp hi
    have aux (b : Bool) (hm : e ∈ d.twigSteps j b) : e.1 ∈ d.points ∧ e.2 ∈ d.points := by
      have hh := a.twig j (List.mem_range.mp hj) b
      have both := hh.both hm
      rw [hh] at both
      have sub : I.principal (I.endpoint j b) :: (d.twigSteps j b).map Prod.snd ⊆ d.points := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact principal_in d _
        apply List.mem_append_left
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨j,hj,?_⟩
        cases b
        · exact List.mem_append_left _ hx
        · exact List.mem_append_right _ hx
      exact both.imp (fun h => sub h) (fun h => sub h)
    exact (List.mem_append.mp he).elim (aux false) (aux true)
  · obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hi
    have sub : (d.auxSteps i).map Prod.fst ++ [d.finish true (extra (i,true))] ⊆ d.points :=
      fun _ hx => List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,hi,hx⟩)
    exact ((a.aux i hi).both he).imp (fun h => sub h) (fun h => sub h)

theorem PathsAt.split (hd : ((d.used s).x ++ (d.used s).y).Nodup) :
    splitLists (d.used s).x (d.used s).y (d.used s).edges := by
  refine ⟨fun i hi h => (List.nodup_append.mp hd).2.2 i h i hi rfl,?_⟩
  intro x y he
  obtain ⟨e,he,eq⟩ := List.mem_map.mp he
  obtain ⟨he,hs⟩ := List.mem_filter.mp he
  have side : e.1.side = s := beq_iff_eq.mp hs
  have side' := (a.legal e he).same.symm.trans side
  have xmem (z : Vertex) (hz : z ∈ d.points) (hs : z.side = s) (hc : z.color = s) :
      z.rank ∈ (d.used s).x := List.mem_map_of_mem (List.mem_filter.mpr ⟨hz,by simp [hs,hc]⟩)
  have ymem (z : Vertex) (hz : z ∈ d.points) (hs : z.side = s) (hc : z.color ≠ s) :
      z.rank ∈ (d.used s).y := List.mem_map_of_mem (List.mem_filter.mpr ⟨hz,by simp [hs,hc]⟩)
  obtain ⟨h₁,h₂⟩ := a.points he
  unfold paidEdge at eq
  split at eq
  · contradiction
  · rename_i hn
    rw [side] at eq
    split at eq
    · rename_i hx
      cases eq
      exact Or.inl ⟨xmem _ h₁ side hx,ymem _ h₂ side' (fun h => hn (hx.trans h.symm))⟩
    · rename_i hx
      cases eq
      have hy : e.2.color = s := by
        cases c : e.1.color <;> cases b : e.2.color <;> cases s <;> simp_all only [Bool.true_eq_false,
          Bool.false_eq_true,not_false_eq_true,ne_eq,not_true_eq_false]
      exact Or.inl ⟨xmem _ h₂ side' hy,ymem _ h₁ side hx⟩

#print axioms PathsAt.points
#print axioms PathsAt.split

end Cut.Join.Grid.Width
