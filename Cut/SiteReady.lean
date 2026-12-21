import Cut.SiteSelect

/-!
Choose the root in the selected color class and restrict the weights
to the pruned tree. A second site of the same color supplies the
initial two-edge path for compression.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset
open scoped Classical

variable {V : Type*}

structure Ready [Fintype V] (R : Rooting V) (S : Finset V) (χ : V → Bool)
    (t w : V → ℕ) (C K : ℕ) : Prop
    extends Rich S χ (χ R.root) t w C K (Fintype.card V) where
  proper : Compress.Proper R χ
  start : R.root ∈ S
  other : ∃ v ∈ S, v ≠ R.root ∧ χ v = χ R.root

variable [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {x : V} {K C : ℕ}

theorem Spread.ready (h : Spread T x C K) (k : 2 ≤ K) (c : 2*(100*Root.Λ) ≤ C) :
    ∃ (U : Finset V) (R : Rooting V) (b : Prune T R U) (S : Finset U)
      (χ : U → Bool) (w : U → ℕ), Ready b.core S χ (fun z => demand T U z.val) w C K := by
  obtain ⟨χ,hχ⟩ := bipartition h.tree x
  obtain ⟨B,d,hs,r⟩ := h.select k (le_trans (by decide) c) χ
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (r.count c)
  obtain ⟨R,hr,hg⟩ := Rooting.exists_graph h.tree u
  have bu := (side_mem.mp hu).1
  have bv := (side_mem.mp hv).1
  have b : Based T R := ⟨hg,by rw [hr]; exact inner_mem.mp (hs bu)⟩
  let U := pruned T B
  have sub : B ⊆ U := hs.trans (b.remaining B)
  let a := b.prune B
  have root : a.core.root.val = u := hr
  have color : χ a.core.root.val = d := by rw [root]; exact (side_mem.mp hu).2
  refine ⟨U,R,a,B.subtype (· ∈ U),fun z => χ z.val,fun z => asset T B x z.val,
    ?_,hχ.prune a,mem_subtype.mpr (root.symm ▸ bu),
    ⟨⟨v,sub bv⟩,mem_subtype.mpr bv,?_,?_⟩⟩
  · rw [color,Fintype.card_coe]
    exact r.restrict sub
  · intro e
    exact ne (root.symm.trans (congrArg Subtype.val e.symm))
  exact (side_mem.mp hv).2.trans color.symm

#print axioms Spread.ready

end Cut.Piles
