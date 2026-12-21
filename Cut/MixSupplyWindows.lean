import Cut.MixSupplySeparated

/-!
The windows are indexed by their leaves. Distinct indices give
distinct leaf-parent pairs. Even after including each such parent,
the chosen pieces are separated by more than eight edges.
-/

namespace Cut.MixSupply
open Filter Finset
open scoped Classical

structure Windows (T : Family) (H : Sets T) : Prop where
  supply : ∃ (pairs leaves branches : Sets T) (D d : ℕ), 3 ≤ d ∧
    Linear (orders T) (fun i => (pairs i).card) ∧
    Linear (orders T) (fun i => (leaves i).card) ∧
    Linear (orders T) (fun i => (branches i).card) ∧
    ∀ i, Disjoint (pairs i) (leaves i) ∧
      (T i).Separated 20 (pairs i ∪ leaves i) ∧ (T i).Separated 20 (branches i) ∧
      (∀ x ∈ pairs i ∪ leaves i, ∀ y ∈ branches i, ¬ (T i).Reach 10 x y) ∧
      (∀ x ∈ pairs i ∪ leaves i, x ∈ (T i).leaf ∧ (T i).Clear (H i) D 20 x) ∧
      ∀ y ∈ branches i, (T i).G.degree y = d ∧ (T i).Clear (H i) D 20 y

theorem Tree.Clear.mono {T : Tree} {H : Finset T.V} {x : T.V} {D E r : ℕ}
    (a : T.Clear H D r x) (le : D ≤ E) : T.Clear H E r x :=
  fun y hy => ⟨(a y hy).1,(a y hy).2.trans le⟩

theorem windows {T : Family} {H : Sets T} (a : Mixed T) (h : Sparse T H) : Windows T H := by
  obtain ⟨s,K,ls,sp⟩ := h.clean_leaf a
  obtain ⟨b,M,d,degree,lb,bp⟩ := h.clean_branch a
  obtain ⟨u,v,lu,lv,cut⟩ := clip a s b ls lb (fun i => (sp i).1)
  obtain ⟨p,q,lp,lq,halves⟩ := split_leaves a u lu
  refine ⟨p,q,v,max K M,d,degree,lp,lq,lv,?_⟩
  intro i
  obtain ⟨pi,qi,dis⟩ := halves i
  obtain ⟨us,vb,apart⟩ := cut i
  have sub := union_subset pi qi
  refine ⟨dis,(sp i).1.sub (sub.trans us),(bp i).1.sub vb,
    fun x hx => apart x (sub hx),?_,?_⟩
  · intro x hx
    obtain ⟨leaf,clean⟩ := (sp i).2 x (us (sub hx))
    exact ⟨leaf,clean.mono (le_max_left _ _)⟩
  intro y hy
  obtain ⟨deg,clean⟩ := (bp i).2 y (vb hy)
  exact ⟨deg,clean.mono (le_max_right _ _)⟩

#print axioms windows

end Cut.MixSupply
