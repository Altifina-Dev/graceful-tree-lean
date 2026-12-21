import Cut.MixMarkTally

/-!
Test every possible requested repair in advance. The central
queries allow repeated ports, which only lower the number of
events that have to occur.
-/

namespace Cut.MixMark.Library
open MixRepair MixMenu Finset
open scoped Classical
noncomputable section

variable {path : Bool} {M K : ℤ} {r : ℕ} (p : Library path M K r)
    (c : Rates (width r))

theorem ordinary_test {q : Probe} (hq : q ∈ probes path M) :
    c.θ^6 * (tests path M K q).card ≤ (Pick.menus (p.menu c)).avg
      (fun x => tally (tests path M K q) (ask path M q) (p.whole c x)) := by
  refine tally_lower (fun s hs => ?_)
  have hk := p.scale.size
  have hm : 100*K ≤ M := by have := p.scale.small; omega
  have size := (ask_size hq s).trans (show 5 ≤ 6 by decide)
  refine relabel (p.pool.designated c p.lib (ask_tags hk hm hq hs)
    size (ask_compatible hk hm hq hs)) ?_
  exact fun x h z m => (p.mem_whole c x z).mpr (h z m)

theorem packet_test {C : Finset Rotation.Fresh.Test} (hC : C ∈ scripts path K) :
    c.θ^24 * (slotSet K).card ≤ (Pick.menus (p.menu c)).avg
      (fun x => tally (slotSet K) (query C) (p.active c x)) := by
  refine tally_lower (fun s hs => ?_)
  have hk : 0 ≤ K := by have := p.scale.size; omega
  have sub := query_subset hk hC hs
  let f (z : ↥(query C s)) : ↥(allPorts path K) := ⟨z.val,sub z.property⟩
  have size : ((query C s).attach.image f).card ≤ 24 :=
    card_image_le.trans (by rw [card_attach]; exact query_size hk hC s)
  refine relabel (p.pool.ports c _ size) ?_
  exact fun x h z m => (p.mem_active c x z).mpr
    ⟨sub m,h _ (mem_image_of_mem f (mem_attach _ ⟨z,m⟩))⟩

theorem mark_test {J : Type*} {u : Finset J} {f : J → Finset Asset} {d : ℕ}
    (size : ∀ j ∈ u, (f j).card ≤ d)
    (fit : ∀ j ∈ u, Dict.Compatible (f j) (claim path))
    (ok : ∀ j ∈ u, ∀ y ∈ f j, y.Allowed path M ∧ Initial path y) :
    c.ψ^d * u.card ≤ (Pick.menus (p.menu c)).avg
      (fun x => tally u f (p.pool.store.marked c x)) := by
  refine tally_lower (fun j hj => ?_)
  refine relabel (p.mark_sets c _ (size j hj) (fit j hj) (ok j hj)) ?_
  exact fun x h y hy => (p.pool.store.mem_marked c x).mpr (h y hy)

#print axioms ordinary_test
#print axioms packet_test
#print axioms mark_test

end
end Cut.MixMark.Library
