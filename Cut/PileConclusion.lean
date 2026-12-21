import Cut.PileDominant
import Cut.RootLabeling
import Cut.Reduction

/-!
The one-parent and two-parent constructions on the original tree.
Separating out these cases leaves a linear number of leaves away
from any largest pile, with no second pile exceeding a fixed
multiple of the number of nonleaves.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset
open scoped Classical

universe u

variable {V : Type u} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {x y : V}

theorem one (ht : T.IsTree) (hn : 2 ≤ Fintype.card V)
    (size : Root.Λ * (Fintype.card V - (pile T x).card) < Fintype.card V) :
    Graceful T := single Root.rooted ht hn size

theorem two (ht : T.IsTree) (ne : x ≠ y)
    (q : 1 ≤ Fintype.card V - leaves T)
    (s : 100*Root.Λ*(Fintype.card V - leaves T) ≤ (pile T x).card)
    (t : 100*Root.Λ*(Fintype.card V - leaves T) ≤ (pile T y).card) :
    Graceful T := two_parents Root.rooted ht ne q s t

theorem no_inner (ht : T.IsTree)
    (tiny : Fintype.card V - leaves T = 0) : Graceful T := by
  classical
  have empty : inner T = ∅ := card_eq_zero.mp ((inner_card T).trans tiny)
  have leaf (x : V) : T.degree x = 1 := by
    by_contra h
    have := inner_mem.mpr h
    simp [empty] at this
  have count := T.sum_degrees_eq_twice_card_edges
  simp only [leaf,sum_const,card_univ,smul_eq_mul,mul_one] at count
  have size : Fintype.card T.edgeSet ≤ 1 := by
    rw [← SimpleGraph.edgeFinset_card]
    have := ht.card_edgeFinset
    omega
  haveI := Fintype.card_le_one_iff_subsingleton.mp size
  exact ⟨Fintype.equivFin V,(realizes_iff _ ht _).mpr (fun _ _ _ => Subsingleton.elim _ _)⟩

def Dispersed : Prop :=
  ∃ D : ℕ, 0 < D ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsTree → 1 ≤ Fintype.card V - leaves G →
      D * (Fintype.card V - leaves G) ≤ Fintype.card V - 1 →
      ∀ x : V, (∀ y, (pile G y).card ≤ (pile G x).card) →
      Fintype.card V ≤ Root.Λ * (Fintype.card V - (pile G x).card) →
      (∀ y, x ≠ y → (pile G y).card < 100*Root.Λ*(Fintype.card V - leaves G)) →
      Graceful G

theorem few (other : Dispersed.{u}) : FewNonleaves.{u} := by
  obtain ⟨D,d,rest⟩ := other
  refine ⟨D,d,?_⟩
  intro V _ G _ ht hn hd
  by_cases q : 1 ≤ Fintype.card V - leaves G
  · haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x,_,largest⟩ := exists_max_image univ (fun x => (pile G x).card) univ_nonempty
    by_cases small : Root.Λ * (Fintype.card V - (pile G x).card) < Fintype.card V
    · exact one ht hn small
    by_contra ng
    apply ng
    apply rest G ht q hd x (fun y => largest _ (mem_univ y)) (le_of_not_gt small)
    intro y ne
    by_contra! h
    exact ng (two ht ne q (h.trans (largest y (mem_univ _))) h)
  exact no_inner ht (by omega)

#print axioms one
#print axioms two
#print axioms few

end Cut.Piles
