import Cut.SiteRich

/-!
Derive the weighted site hypotheses directly on the original tree.
The threshold for the ratio of edges to nonleaves can be chosen
after the individual site costs and the desired total supply.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {R : Rooting V} {x : V} {K C : ℕ}

noncomputable def asset (T : SimpleGraph V) [DecidableRel T.Adj] (S : Finset V) (x v : V) :=
  if v ∈ S then supply T x v else 0

theorem Based.remaining (b : Based T R) (S : Finset V) : inner T ⊆ pruned T S :=
  fun _ h => (b.prune S).retain _ (inner_mem.mp h)

theorem Spread.select (h : Spread T x C K) (k : 2 ≤ K) (c : 1 ≤ C) (χ : V → Bool) :
    ∃ B : Finset V, ∃ d : Bool, B ⊆ inner T ∧
      Rich B χ d (demand T (pruned T B)) (asset T B x) C K (pruned T B).card := by
  obtain ⟨R,b⟩ := h.based
  have pos (S : Finset V) : 1 ≤ (pruned T S).card :=
    h.someInner.trans (card_le_card (b.remaining S))
  obtain ⟨B,d,hs,_,hm,ht⟩ := choose_sites χ (pileSize T) (supply T x)
    (h.largest_site b k) (fun v hv => (if_neg hv).symm) c (pos _) (h.enough b k)
  refine ⟨B,d,hs.trans (filter_subset _ _),pos _,hm,?_,?_,?_,?_,?_⟩
  · intro v hv
    rw [b.site_demand,if_pos hv]
    exact (mem_filter.mp (hs hv)).2
  · intro v hv
    rw [b.site_demand,if_neg hv]
  · intro v
    rw [b.site_demand,asset,supply]
    split
    · split <;> omega
    exact le_rfl
  · intro v
    unfold asset supply
    split
    · split
      · exact Nat.zero_le _
      next ne =>
        exact (h.bounded _ (Ne.symm ne)).le.trans
          (Nat.mul_le_mul_left _ (card_le_card (b.remaining B)))
    exact Nat.zero_le _
  rw [b.grow_order hs]
  apply ht.trans
  apply sum_le_sum
  intro v hv
  exact le_of_eq (if_pos (side_mem.mp hv).1).symm

end Cut.Piles
