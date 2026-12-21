import Cut.FreePassChains

/-!
Preserve the exact list of exceptional edges along one itinerary.
The bridge edges and the two incidence paths all cross the cut, and
all auxiliary paths are traversed in their given direction. Thus only
the auxiliary paths contribute, in order.
-/

namespace Cut.Join

open List Exchange Packets

variable {p k n₁ n₂ N A B : ℕ} {u : Layout p N n₁ n₂ A B} {old₁ old₂ : List ℕ}
    {mate len : ℕ → ℕ} {f : ℕ → List Edge} {mid : ℕ → List ℕ}

variable {aux : Paths} {s t : Bool} {x y : ℕ} {ms : List Meeting} {zs : List Stop}

theorem Bridges.no_miss (b : Bridges u old₁ old₂ mate len f mid)
    (h : Paired p mate (cross s x y)) :
    (directed f s x y).filter (missed u.cut) = [] := by
  have he : (f (cross s x y).1).filter (missed u.cut) = [] := by
    have hc := length_eq_zero_iff.mp b.crossed
    rw [filter_flatMap] at hc
    exact flatMap_eq_nil_iff.mp hc _ (mem_range.mpr h.1)
  cases s
  · exact he
  · exact length_eq_zero_iff.mp ((reflect_missed _ _).trans (length_eq_zero_iff.mpr he))

theorem Itinerary.travel_fine (it : Itinerary s x t y ms zs)
    (b : Bridges u old₁ old₂ mate len f mid) (hm : ∀ m ∈ ms, Paired p mate m)
    (hz : ∀ z ∈ zs, Ready u aux z) :
    ∃ es, Trip u aux f mid len s x t y ms zs es ∧ VisitsAll f ms es ∧
      es.filter (missed u.cut) = (zs.flatMap (piece aux)).filter (missed u.cut) := by
  induction it with
  | direct s x y =>
    have ph := b.passage (s := s) (x := x) (y := y) (hm _ (mem_cons_self ..))
    refine ⟨directed f s x y,⟨ph.walk,?_,?_,?_⟩,?_,?_⟩
    · simpa only [flatMap_nil,flatMap_singleton,singleton_append,nil_append] using ph.first
    · simpa only [length_singleton,Nat.one_mul,map_nil,sum_nil,map_singleton,sum_singleton,
        Nat.add_zero] using ph.length
    · simpa only [flatMap_nil,flatMap_singleton,nil_append] using ph.fees
    · intro m hm e he
      obtain rfl := mem_singleton.mp hm
      exact drawn_directed f s x y he
    · exact b.no_miss (hm _ (mem_cons_self ..))
  | @next s t x z y ms zs it ih =>
    obtain ⟨hp,hr⟩ := forall_mem_cons.mp hm
    obtain ⟨⟨hw,hl⟩,hz'⟩ := forall_mem_cons.mp hz
    obtain ⟨es,h,visit,exc⟩ := ih hr hz'
    have ph := b.passage hp
    refine ⟨directed f s x z.first ++ piece aux (!s,z) ++ es,
      ⟨(ph.walk.append hw).append h.walk,?_,?_,?_⟩,?_,?_⟩
    · rw [map_append,map_append]
      refine ((ph.first.append_right _).append h.first).trans ?_
      rw [perm_iff_count]
      intro n
      simp only [flatMap_cons,points,count_append,count_cons,count_nil]
      omega
    · have h₁ := ph.length
      have h₂ := h.length
      simp only [length_append,length_cons,Nat.succ_mul ms.length,map_cons,sum_cons]
      dsimp only at hl
      omega
    · unfold codes
      rw [map_append,map_append]
      refine ((ph.fees.append_right _).append h.fees).trans ?_
      rw [perm_iff_count]
      intro n
      simp only [flatMap_cons,codes,count_append]
      omega
    · intro m hm e he
      rcases mem_cons.mp hm with rfl | hm
      · exact (drawn_directed f s x z.first he).mono
          (fun _ hx => mem_append_left _ (mem_append_left _ hx))
      · exact (visit m hm e he).mono (fun _ hx => mem_append_right _ hx)
    · rw [filter_append,filter_append,b.no_miss hp,nil_append,exc,flatMap_cons,filter_append]

#print axioms Itinerary.travel_fine

variable {stem : Paths} {a b : ℕ} {c : Link} {q : Start} {rs : Packet}

theorem segment_fine (br : Bridges u old₁ old₂ mate len f mid)
    (crossing : (stemEdges stem c).filter (missed u.cut) = [])
    (ha : anchored u stem c.left a) (hb : anchored u stem c.right b)
    (he : q.link = c.add A B) (hq : q.ok)
    (hm : ∀ m ∈ meetings q rs, Paired p mate m)
    (hz : ∀ z ∈ visits q rs, Ready u aux z)
    (hl : q.base + packetValue rs + (((meetings q rs).map Prod.fst).map len).sum =
      q.link.target + ((meetings q rs).map Prod.fst).length * (2*A)) :
    ∃ es, Segment u stem aux f mid a b c (meetings q rs) (visits q rs) es ∧
      VisitsAll f (meetings q rs) es ∧
      es.filter (missed u.cut) = ((visits q rs).flatMap (piece aux)).filter (missed u.cut) := by
  obtain ⟨es,trip,visit,exc⟩ := (itinerary q hq rs).travel_fine br hm hz
  have hw := trip.walk
  have ht := trip.length
  have hs := trip.first
  rw [he] at hw hs
  rw [he,visits_value] at ht
  refine ⟨twig stem c.left ++ es ++ reflect (twig stem c.right),
    ⟨(ha.1.append hw).append hb.1.reflect,?_,?_,?_⟩,?_,?_⟩
  · rw [length_append,length_append,reflect,length_map,length_reverse,ha.2,hb.2]
    rw [Start.base,he,length_map] at hl
    simp only [Link.base,Link.add,Incidence.add] at ht hl
    omega
  · rw [map_append,map_append]
    have hr : ((reflect (twig stem c.right)).map Prod.fst).Perm
        ((twig stem c.right).map Prod.snd) := by
      simpa only [reflect,map_map,Function.comp_def,Prod.fst_swap] using
        (List.reverse_perm (twig stem c.right)).map Prod.snd
    refine ((hs.append_left _).append hr).trans ?_
    rw [perm_iff_count]
    intro n
    simp only [stemLabels,Link.add,Incidence.add,count_append]
    omega
  · unfold codes
    rw [map_append,map_append]
    refine ((trip.fees.append_left _).append (code_reflect _ _)).trans ?_
    rw [perm_iff_count]
    intro n
    simp only [codes,stemEdges,map_append,count_append]
    omega
  · intro m hm e he
    exact (visit m hm e he).mono (fun _ hx => mem_append_left _ (mem_append_right _ hx))
  · rw [stemEdges,filter_append,append_eq_nil_iff] at crossing
    have hr : (reflect (twig stem c.right)).filter (missed u.cut) = [] :=
      length_eq_zero_iff.mp ((reflect_missed _ _).trans (length_eq_zero_iff.mpr crossing.2))
    rw [filter_append,filter_append,crossing.1,hr,nil_append,append_nil,exc]

#print axioms segment_fine

end Cut.Join
