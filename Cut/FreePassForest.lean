import Cut.FreePassChains
import Cut.JoinForest

/-!
Applying the itinerary construction of JoinForest to the whole subdivision.
Every outer mark starts one bridge. The list of first coordinates of the
meetings therefore recovers every bridge.
-/

namespace Cut.Join

open List Exchange Packets

variable {k n₁ n₂ N A B K D h H M : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B}
    {old₁ old₂ : List ℕ} {cs : List Link} {xs ys : List Aux}
    {ss : List Start} {qs : List Packet} {j d mate len : ℕ → ℕ} {ps ws : List Path}
    {a b : ℕ → ℕ} {stem aux : Paths} {f : ℕ → List Edge} {mid : ℕ → List ℕ}

namespace Complete

variable (h₀ : Complete k K D N h n₁ n₂ A B H M old₁ old₂ cs xs ys ss qs j d mate len ps ws)

include h₀

theorem segments_at_edges (br : Bridges u old₁ old₂ mate len f mid)
    (forest : Forest u stem aux cs xs ys a b) {i : ℕ} (hi : i < cs.length) :
    ∃ es, Segment u stem aux f mid (a i) (b i) (item cs i)
      (connection ss qs j i) (journey ss qs j i) es ∧ VisitsAll f (connection ss qs j i) es := by
  have hs : i < ss.length := h₀.starts_length.symm ▸ hi
  refine segment_edges br (forest.left i hi) (forest.right i hi) (h₀.link_at hi)
    (h₀.packets.extras _ (item_mem hs)) ?_ ?_ (h₀.lengths i hi)
  · intro m hm
    have hm' : m ∈ allMeetings ss qs j := mem_flatMap.mpr ⟨i,mem_range.mpr hs,hm⟩
    exact ⟨mem_range.mp (h₀.outer.subset (mem_map.mpr ⟨_,hm',rfl⟩)),h₀.paired m hm'⟩
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp (h₀.all_visits.subset
      (mem_flatMap.mpr ⟨i,mem_range.mpr hi,hz⟩))
    exact (forest.paths v hv).ready

private theorem collect {α : Type} (read : Edge → α) (inc : Link → List α)
    (port : Stop → List α) (bridge : ℕ → List α) (g : ℕ → List Edge)
    (hp : ∀ z, port (plus A B z) = port z)
    (he : ∀ i < cs.length, ((g i).map read).Perm
      (inc (item cs i) ++ (journey ss qs j i).flatMap port ++
        (connection ss qs j i).flatMap (fun m => bridge m.1))) :
    (((range cs.length).flatMap g).map read).Perm
      (cs.flatMap inc ++ (stock xs ys).flatMap port ++ (range (2*k-1)).flatMap bridge) := by
  have hc := indexed_map cs id
  rw [map_id] at hc
  have hc' := congrArg (List.flatMap inc) hc
  simp only [flatMap_map,id_eq] at hc'
  have hv := h₀.all_visits.flatMap_right port
  rw [flatMap_assoc,flatMap_map] at hv
  simp only [hp] at hv
  have hm := h₀.all_first.flatMap_right bridge
  rw [flatMap_map,flatMap_assoc] at hm
  rw [map_flatMap]
  refine (Perm.flatMap_left _ (fun i hi => he i (mem_range.mp hi))).trans ?_
  refine (flatMap_append_perm _ _ _).symm.trans (Perm.append ?_ hm)
  exact (flatMap_append_perm _ _ _).symm.trans ((Perm.of_eq hc').append hv)

theorem segments_edges (br : Bridges u old₁ old₂ mate len f mid)
    (forest : Forest u stem aux cs xs ys a b) :
    ∃ g, Segments u stem aux cs xs ys a b f mid g ∧
      ∀ e ∈ (range (2*k-1)).flatMap f, Drawn ((range cs.length).flatMap g) e := by
  have get (i : ℕ) : ∃ es, i < cs.length → Segment u stem aux f mid (a i) (b i) (item cs i)
      (connection ss qs j i) (journey ss qs j i) es ∧ VisitsAll f (connection ss qs j i) es := by
    by_cases hi : i < cs.length
    · obtain ⟨es,he⟩ := h₀.segments_at_edges br forest hi
      exact ⟨es,fun _ => he⟩
    · exact ⟨[],fun h => (hi h).elim⟩
  let g := fun i => Classical.choose (get i)
  have hg (i : ℕ) (hi : i < cs.length) : Segment u stem aux f mid (a i) (b i)
      (item cs i) (connection ss qs j i) (journey ss qs j i) (g i) :=
    (Classical.choose_spec (get i) hi).1
  refine ⟨g,⟨fun i hi => (hg i hi).walk,fun i hi => (hg i hi).length,?_,?_⟩,?_⟩
  · exact h₀.collect Prod.fst (stemLabels u stem) (points u aux) mid g (fun _ => rfl)
      (fun i hi => (hg i hi).first)
  · have hc := h₀.collect (code u.cut) (fun c => codes u.cut (stemEdges stem c))
      (fun z => codes u.cut (piece aux z)) (fun i => codes u.cut (f i)) g (fun _ => rfl)
      (fun i hi => (hg i hi).fees)
    simpa only [codes,oldEdges,map_append,map_flatMap] using hc
  · intro e he
    obtain ⟨x,hx,he⟩ := mem_flatMap.mp he
    obtain ⟨m,hm,rfl⟩ := mem_map.mp (h₀.all_first.symm.subset hx)
    obtain ⟨i,hi,hm⟩ := mem_flatMap.mp hm
    have visit : VisitsAll f (connection ss qs j i) (g i) :=
      (Classical.choose_spec (get i) (mem_range.mp hi)).2
    exact (visit m hm e he).mono (fun _ hx => mem_flatMap.mpr ⟨i,hi,hx⟩)

end Complete

#print axioms Complete.segments_edges

end Cut.Join
