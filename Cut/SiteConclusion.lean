import Cut.SiteCopies

/-!
The dispersed case only needs a numerical completion on a rooted
tree with sufficiently many leaves at every selected site.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset List Twin
open scoped Classical

universe u

variable {V : Type u} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {x : V} {K C : ℕ}

def Paid (R : Rooting V) (S : Finset V) (t : V → ℕ) (n : ℕ) : Prop :=
  ∃ (f : V → ℕ) (rs : List Row),
    (rs.map Row.p).Perm ((copies S t).map f) ∧
    (univ.toList.map f ++ rs.map Row.x).Perm (List.range n) ∧
    (univ.toList.map (dist R f) ++ rs.map Row.pay).Perm (List.range n)

def Completion (C K : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (R : Rooting V) (S : Finset V) (χ : V → Bool)
    (t w : V → ℕ), Ready R S χ t w C K →
    ∀ n : ℕ, n = Fintype.card V + ∑ v ∈ S, t v → Paid R S t n

theorem Spread.finish (h : Spread T x C K) (k : 2 ≤ K) (c : 2*(100*Root.Λ) ≤ C)
    (complete : Completion.{u} C K) : Graceful T := by
  obtain ⟨U,R,b,S,χ,w,a⟩ := h.ready k c
  have parents := b.parents a.outside
  have order := parents.length_eq
  rw [length_map,copies_length] at order
  obtain ⟨f,rs,fit,labels,lengths⟩ :=
    complete _ _ _ _ _ a (Fintype.card V) (by rw [← order,add_comm,removed_size])
  apply b.assemble f rs _ labels lengths
  simpa only [Prune.asks,List.map_map,Function.comp_def] using fit.trans (parents.map f).symm

theorem dispersed (k : 2 ≤ K) (c : 2*(100*Root.Λ) ≤ C)
    (complete : Completion.{u} C K) : Dispersed.{u} := by
  refine ⟨siteRatio C K,siteRatio_pos _ _,?_⟩
  intro V _ G _ ht q ratio x largest apart bounded
  rw [← inner_card G] at q ratio bounded
  exact Spread.finish (T := G) (x := x)
    ⟨ht,q,ratio,largest,apart,bounded⟩ k c complete

#print axioms dispersed

end Cut.Piles
