import Cut.JoinChains

/-!
Applying all the itineraries at once. The lists of vertices and edges
below are stated directly in terms of the two openings, with no
adjustment to any of the input lengths.
-/

namespace Cut.Join

open List Exchange Packets

variable {k n₁ n₂ N A B K D h H M : ℕ} {u : Layout (2*k-1) N n₁ n₂ A B}
    {old₁ old₂ : List ℕ} {cs : List Link} {xs ys : List Aux}
    {ss : List Start} {qs : List Packet} {j d mate len : ℕ → ℕ} {ps ws : List Path}
    {a b : ℕ → ℕ} {stem aux : Paths} {f : ℕ → List Edge} {mid : ℕ → List ℕ}

def stock (xs ys : List Aux) := tagged false xs ++ tagged true ys

def oldPoints (u : Layout (2*k-1) N n₁ n₂ A B) (stem aux : Paths)
    (cs : List Link) (xs ys : List Aux) :=
  cs.flatMap (stemLabels u stem) ++ (stock xs ys).flatMap (points u aux)

def oldEdges (stem aux : Paths) (cs : List Link) (xs ys : List Aux) :=
  cs.flatMap (stemEdges stem) ++ (stock xs ys).flatMap (piece aux)

/-- The endpoints a,b are prescribed by the skeleton. Each incidence
runs from its specified endpoint out to a mark. -/
structure Forest (u : Layout (2*k-1) N n₁ n₂ A B) (stem aux : Paths)
    (cs : List Link) (xs ys : List Aux) (a b : ℕ → ℕ) : Prop where
  left : ∀ i < cs.length, anchored u stem (item cs i).left (a i)
  right : ∀ i < cs.length, anchored u stem (item cs i).right (b i)
  paths : ∀ z ∈ stock xs ys, original u aux z

structure Segments (u : Layout (2*k-1) N n₁ n₂ A B) (stem aux : Paths)
    (cs : List Link) (xs ys : List Aux) (a b : ℕ → ℕ)
    (f : ℕ → List Edge) (mid : ℕ → List ℕ) (g : ℕ → List Edge) : Prop where
  walk : ∀ i < cs.length, Walk (a i) (b i) (g i)
  length : ∀ i < cs.length, (g i).length = (item cs i).target
  labels : (((range cs.length).flatMap g).map Prod.fst).Perm
    (oldPoints u stem aux cs xs ys ++ (range (2*k-1)).flatMap mid)
  fees : (codes u.cut ((range cs.length).flatMap g)).Perm
    (codes u.cut (oldEdges stem aux cs xs ys) ++ codes u.cut ((range (2*k-1)).flatMap f))

namespace Complete

variable (h₀ : Complete k K D N h n₁ n₂ A B H M old₁ old₂ cs xs ys ss qs j d mate len ps ws)

include h₀

theorem starts_length : ss.length = cs.length := by
  have he := congrArg List.length h₀.packets.links
  simpa only [length_map] using he

theorem link_at {i : ℕ} (hi : i < cs.length) :
    (item ss i).link = (item cs i).add A B := by
  have hs : i < ss.length := h₀.starts_length.symm ▸ hi
  have ht := congrArg (fun l : List Link => l[i]?) h₀.packets.links
  simpa only [getElem?_map,item,getElem?_eq_getElem hs,getElem?_eq_getElem hi,Option.map_some,
    Option.some.injEq,Option.getD_some] using ht

theorem all_visits :
    ((range cs.length).flatMap (journey ss qs j)).Perm ((stock xs ys).map (plus A B)) := by
  rw [← h₀.starts_length,stock,plus_tagged]
  apply visits_all h₀.packets (a := needAt ss) (b := valueAt qs) (H := H) (M := M) (d := d)
  rw [h₀.starts_length]
  exact h₀.plan

theorem all_first :
    (((range cs.length).flatMap (connection ss qs j)).map Prod.fst).Perm (range (2*k-1)) := by
  rw [← h₀.starts_length]
  exact h₀.outer

theorem segments_at (br : Bridges u old₁ old₂ mate len f mid)
    (forest : Forest u stem aux cs xs ys a b) {i : ℕ} (hi : i < cs.length) :
    ∃ es, Segment u stem aux f mid (a i) (b i) (item cs i)
      (connection ss qs j i) (journey ss qs j i) es := by
  have hs : i < ss.length := h₀.starts_length.symm ▸ hi
  refine segment br (forest.left i hi) (forest.right i hi) (h₀.link_at hi)
    (h₀.packets.extras _ (item_mem hs)) ?_ ?_ (h₀.lengths i hi)
  · intro m hm
    have hm' : m ∈ allMeetings ss qs j := mem_flatMap.mpr ⟨i,mem_range.mpr hs,hm⟩
    exact ⟨mem_range.mp (h₀.outer.subset (mem_map.mpr ⟨_,hm',rfl⟩)),h₀.paired m hm'⟩
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp (h₀.all_visits.subset
      (mem_flatMap.mpr ⟨i,mem_range.mpr hi,hz⟩))
    exact (forest.paths v hv).ready

end Complete

#print axioms Complete.segments_at

namespace Complete

variable (h₀ : Complete k K D N h n₁ n₂ A B H M old₁ old₂ cs xs ys ss qs j d mate len ps ws)

include h₀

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

theorem segments (br : Bridges u old₁ old₂ mate len f mid)
    (forest : Forest u stem aux cs xs ys a b) :
    ∃ g, Segments u stem aux cs xs ys a b f mid g := by
  have get (i : ℕ) : ∃ es, i < cs.length → Segment u stem aux f mid (a i) (b i) (item cs i)
      (connection ss qs j i) (journey ss qs j i) es := by
    by_cases hi : i < cs.length
    · obtain ⟨es,he⟩ := h₀.segments_at br forest hi
      exact ⟨es,fun _ => he⟩
    · exact ⟨[],fun h => (hi h).elim⟩
  let g := fun i => Classical.choose (get i)
  have hg (i : ℕ) (hi : i < cs.length) : Segment u stem aux f mid (a i) (b i)
      (item cs i) (connection ss qs j i) (journey ss qs j i) (g i) :=
    Classical.choose_spec (get i) hi
  refine ⟨g,fun i hi => (hg i hi).walk,fun i hi => (hg i hi).length,?_,?_⟩
  · exact h₀.collect Prod.fst (stemLabels u stem) (points u aux) mid g (fun _ => rfl)
      (fun i hi => (hg i hi).first)
  · have hc := h₀.collect (code u.cut) (fun c => codes u.cut (stemEdges stem c))
      (fun z => codes u.cut (piece aux z)) (fun i => codes u.cut (f i)) g (fun _ => rfl)
      (fun i hi => (hg i hi).fees)
    simpa only [codes,oldEdges,map_append,map_flatMap] using hc

end Complete

#print axioms Complete.segments

end Cut.Join
