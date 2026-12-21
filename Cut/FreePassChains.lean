import Cut.FreePassBridges
import Cut.JoinChains

/-!
Each bridge survives the concatenation of the paths of one connection.
These are the itinerary and segment constructions in JoinChains, with
edge inclusion recorded at both stages.
-/

namespace Cut.Join

open List Exchange Packets

variable {p k n₁ n₂ N A B : ℕ} {u : Layout p N n₁ n₂ A B} {old₁ old₂ : List ℕ}
    {mate len : ℕ → ℕ} {f : ℕ → List Edge} {mid : ℕ → List ℕ}

variable {aux : Paths} {s t : Bool} {x y : ℕ} {ms : List Meeting} {zs : List Stop}

/-- A walk contains every edge of every bridge on its itinerary. -/
def VisitsAll (f : ℕ → List Edge) (ms : List Meeting) (es : List Edge) : Prop :=
  ∀ m ∈ ms, ∀ e ∈ f m.1, Drawn es e

theorem drawn_directed (f : ℕ → List Edge) (s : Bool) (x y : ℕ) {e : Edge}
    (h : e ∈ f (cross s x y).1) : Drawn (directed f s x y) e := by
  cases s
  · exact Drawn.of_mem h
  · exact (Drawn.of_mem h).reflect

theorem Itinerary.travel_edges (it : Itinerary s x t y ms zs)
    (b : Bridges u old₁ old₂ mate len f mid) (hm : ∀ m ∈ ms, Paired p mate m)
    (hz : ∀ z ∈ zs, Ready u aux z) :
    ∃ es, Trip u aux f mid len s x t y ms zs es ∧ VisitsAll f ms es := by
  induction it with
  | direct s x y =>
    have ph := b.passage (s := s) (x := x) (y := y) (hm _ (mem_cons_self ..))
    refine ⟨directed f s x y,⟨ph.walk,?_,?_,?_⟩,?_⟩
    · simpa only [flatMap_nil,flatMap_singleton,singleton_append,nil_append] using ph.first
    · simpa only [length_singleton,Nat.one_mul,map_nil,sum_nil,map_singleton,sum_singleton,
        Nat.add_zero] using ph.length
    · simpa only [flatMap_nil,flatMap_singleton,nil_append] using ph.fees
    · intro m hm e he
      obtain rfl := mem_singleton.mp hm
      exact drawn_directed f s x y he
  | @next s t x z y ms zs it ih =>
    obtain ⟨hp,hr⟩ := forall_mem_cons.mp hm
    obtain ⟨⟨hw,hl⟩,hz'⟩ := forall_mem_cons.mp hz
    obtain ⟨es,h,visit⟩ := ih hr hz'
    have ph := b.passage hp
    refine ⟨directed f s x z.first ++ piece aux (!s,z) ++ es,
      ⟨(ph.walk.append hw).append h.walk,?_,?_,?_⟩,?_⟩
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

#print axioms Itinerary.travel_edges

variable {stem : Paths} {a b : ℕ} {c : Link} {q : Start} {rs : Packet}

theorem segment_edges (br : Bridges u old₁ old₂ mate len f mid)
    (ha : anchored u stem c.left a) (hb : anchored u stem c.right b)
    (he : q.link = c.add A B) (hq : q.ok)
    (hm : ∀ m ∈ meetings q rs, Paired p mate m)
    (hz : ∀ z ∈ visits q rs, Ready u aux z)
    (hl : q.base + packetValue rs + (((meetings q rs).map Prod.fst).map len).sum =
      q.link.target + ((meetings q rs).map Prod.fst).length * (2*A)) :
    ∃ es, Segment u stem aux f mid a b c (meetings q rs) (visits q rs) es ∧ VisitsAll f (meetings q rs) es := by
  obtain ⟨es,trip,visit⟩ := (itinerary q hq rs).travel_edges br hm hz
  have hw := trip.walk
  have ht := trip.length
  have hs := trip.first
  rw [he] at hw hs
  rw [he,visits_value] at ht
  refine ⟨twig stem c.left ++ es ++ reflect (twig stem c.right),
    ⟨(ha.1.append hw).append hb.1.reflect,?_,?_,?_⟩,?_⟩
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

#print axioms segment_edges

end Cut.Join
