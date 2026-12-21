import Cut.RootInterface
import Cut.PileAssemble

/-!
When a single pile is large enough, remove just that pile and
root the remaining tree at its parent. The root construction leaves
exactly the same vacancies for leaf labels and for lengths.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset List
open scoped Classical

universe u
variable {V : Type u} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

theorem one_parent (one : Root.Principle.{u}) (ht : T.IsTree) (x : V)
    (nx : T.degree x ≠ 1)
    (size : Root.Λ * (Fintype.card V - (pile T x).card) < Fintype.card V) :
    Graceful T := by
  obtain ⟨R,root,graph⟩ := Rooting.exists_graph ht x
  let K := (pile T x)ᶜ
  have pr : Prune T R K := by
    refine ⟨⟨graph,by rw [root]; exact nx⟩,?_⟩
    intro v nv
    exact Finset.mem_compl.mpr (fun hv => nv (mem_pile.mp hv).2)
  obtain ⟨f,inj,zero,bound,pay⟩ := one pr.core
  have sz : Fintype.card K = Fintype.card V - (pile T x).card := by simp [K]
  have sub : univ.toList.map f ⊆ List.range (Fintype.card V) := by
    intro i hi
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hi
    apply List.mem_range.mpr
    exact (bound v).trans_lt (by rwa [sz])
  obtain ⟨xs,full⟩ := Twin.complement (univ.nodup_toList.map inj) nodup_range sub
  have len : (removed K).length = xs.length := by
    have total := full.length_eq
    simp only [List.length_append,List.length_map,length_toList,card_univ,length_range] at total
    have := removed_size K
    omega
  have fixed (v : V) (hv : v ∈ removed K) : f (pr.up v) = 0 := by
    have hp : v ∈ pile T x := by simpa [K] using hv
    have eq : pr.up v = pr.core.root := by
      apply Subtype.ext
      exact (pr.toBased.in_pile.mp hp).2.trans root.symm
    rw [eq,zero]
  have asks : pr.asks f = replicate xs.length 0 := by
    rw [Prune.asks,List.map_congr_left (g := fun _ => 0) fixed,map_const',len]
  obtain ⟨rs,parents,labels,lengths⟩ := Twin.at_zero xs
  apply pr.assemble f rs
  · rw [asks]
    exact parents
  · exact (labels.append_left _).trans full
  · exact (pay.append lengths).trans full

#print axioms one_parent

end Cut.Piles
