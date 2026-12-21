import Cut.FinePassChains
import Cut.FinePassVisits
import Cut.JoinForest

/-!
Assemble the refined itineraries as in FreePassForest. In addition to
the bridge edges, retain the exact list of exceptions in each chain.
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

theorem segments_at_fine (br : Bridges u old₁ old₂ mate len f mid)
    (forest : Forest u stem aux cs xs ys a b)
    (crossing : ∀ c ∈ cs, (stemEdges stem c).filter (missed u.cut) = []) {i : ℕ} (hi : i < cs.length) :
    ∃ es, Segment u stem aux f mid (a i) (b i) (item cs i)
      (connection ss qs j i) (journey ss qs j i) es ∧ VisitsAll f (connection ss qs j i) es ∧
        es.filter (missed u.cut) = ((journey ss qs j i).flatMap (piece aux)).filter (missed u.cut) := by
  have hs : i < ss.length := h₀.starts_length.symm ▸ hi
  refine segment_fine br (crossing _ (item_mem hi)) (forest.left i hi) (forest.right i hi) (h₀.link_at hi)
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

theorem segments_fine (br : Bridges u old₁ old₂ mate len f mid)
    (forest : Forest u stem aux cs xs ys a b)
    (crossing : ∀ c ∈ cs, (stemEdges stem c).filter (missed u.cut) = []) :
    ∃ g, Segments u stem aux cs xs ys a b f mid g ∧
      (∀ e ∈ (range (2*k-1)).flatMap f, Drawn ((range cs.length).flatMap g) e) ∧
      ∀ i < cs.length, (g i).filter (missed u.cut) =
        ((journey ss qs j i).flatMap (piece aux)).filter (missed u.cut) := by
  have get (i : ℕ) : ∃ es, i < cs.length → Segment u stem aux f mid (a i) (b i) (item cs i)
      (connection ss qs j i) (journey ss qs j i) es ∧ VisitsAll f (connection ss qs j i) es ∧
        es.filter (missed u.cut) = ((journey ss qs j i).flatMap (piece aux)).filter (missed u.cut) := by
    by_cases hi : i < cs.length
    · obtain ⟨es,he⟩ := h₀.segments_at_fine br forest crossing hi
      exact ⟨es,fun _ => he⟩
    · exact ⟨[],fun h => (hi h).elim⟩
  let g := fun i => Classical.choose (get i)
  have hg (i : ℕ) (hi : i < cs.length) : Segment u stem aux f mid (a i) (b i)
      (item cs i) (connection ss qs j i) (journey ss qs j i) (g i) :=
    (Classical.choose_spec (get i) hi).1
  refine ⟨g,⟨fun i hi => (hg i hi).walk,fun i hi => (hg i hi).length,?_,?_⟩,?_,?_⟩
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
      (Classical.choose_spec (get i) (mem_range.mp hi)).2.1
    exact (visit m hm e he).mono (fun _ hx => mem_flatMap.mpr ⟨i,hi,hx⟩)
  · exact fun i hi => (Classical.choose_spec (get i) hi).2.2

theorem exceptional_lists {g : ℕ → List Edge}
    (outer : ∀ x ∈ xs, (piece aux (false,x)).filter (missed u.cut) = [])
    (signs : Signed (charge u.cut aux) ys)
    (good : ∀ q ∈ qs, neutral (charge u.cut aux) q)
    (exc : ∀ i < cs.length, (g i).filter (missed u.cut) =
      ((journey ss qs j i).flatMap (piece aux)).filter (missed u.cut)) :
    ((((range cs.length).flatMap g).filter (missed u.cut)).Perm
      ((ys.flatMap fun y => piece aux (true,y)).filter (missed u.cut))) ∧
    ∀ i < cs.length, balance u.cut (g i) = 0 := by
  constructor
  · have e : ((range cs.length).flatMap g).filter (missed u.cut) =
        (((range cs.length).flatMap (journey ss qs j)).flatMap (piece aux)).filter
          (missed u.cut) := by
      rw [flatMap_assoc,filter_flatMap,filter_flatMap]
      exact flatMap_congr (fun i hi => exc i (mem_range.mp hi))
    have h := (h₀.all_visits.flatMap_right (piece aux)).filter (missed u.cut)
    have hx : (xs.flatMap fun x => piece aux (false,x)).filter (missed u.cut) = [] := by
      rw [filter_flatMap]
      exact flatMap_eq_nil_iff.mpr outer
    rw [e]
    refine h.trans (Perm.of_eq ?_)
    rw [flatMap_map,stock,flatMap_append,tagged,tagged,flatMap_map,flatMap_map,filter_append]
    change (xs.flatMap fun x => piece aux (false,x)).filter (missed u.cut) ++ _ = _
    rw [hx,nil_append]
    rfl
  · intro i hi
    have hg := h₀.journey_balance outer signs good hi
    rw [balance,exc i hi]
    exact hg

end Complete

#print axioms Complete.segments_fine
#print axioms Complete.exceptional_lists

end Cut.Join
