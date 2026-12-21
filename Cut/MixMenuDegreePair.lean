import Cut.MixMenuDegree
import Cut.MixMenuPair

namespace Cut.MixMenu
open Finset
open scoped Classical
noncomputable section

variable {X Y Z : Type*} {n m : ℕ}

theorem Bounded.either {q : X → Finset Z} {f : Y → Finset Z}
    (h : Bounded n q) (g : Bounded m f) :
    Bounded (n+m) (Sum.elim q f) := by
  constructor
  · rintro (x|y)
    · exact (h.size x).trans (Nat.le_add_right _ _)
    exact (g.size y).trans (Nat.le_add_left _ _)
  intro z
  obtain ⟨s,a,b⟩ := h.cover z
  obtain ⟨t,c,d⟩ := g.cover z
  refine ⟨s.map (left X Y) ∪ t.map (right X Y),
    (card_union_le _ _).trans (by simpa using Nat.add_le_add a c),?_⟩
  rintro (x|y) e
  · exact mem_union_left _ (mem_map_of_mem (left X Y) (b x e))
  exact mem_union_right _ (mem_map_of_mem (right X Y) (d y e))

theorem Bounded.both [DecidableEq Z] {q f : X → Finset Z}
    (h : Bounded n q) (g : Bounded m f) :
    Bounded (n+m) (fun x => q x ∪ f x) := by
  refine ⟨fun x => (card_union_le _ _).trans (Nat.add_le_add (h.size x) (g.size x)),?_⟩
  intro z
  obtain ⟨s,a,b⟩ := h.cover z
  obtain ⟨t,c,d⟩ := g.cover z
  refine ⟨s ∪ t,(card_union_le _ _).trans (Nat.add_le_add a c),?_⟩
  exact fun x e => mem_union.mpr ((mem_union.mp e).imp (b x) (d x))

theorem Uses.both [DecidableEq X] {u v : Finset X} {f g : (X → Y) → Prop}
    (a : Uses u f) (b : Uses v g) : Uses (u ∪ v) (fun x => f x ∧ g x) := by
  intro x y h
  exact and_congr (a _ _ fun i e => h _ (mem_union_left _ e))
    (b _ _ fun i e => h _ (mem_union_right _ e))

theorem Uses.not {u : Finset X} {f : (X → Y) → Prop} (a : Uses u f) :
    Uses u (fun x => ¬f x) := fun x y h => not_congr (a x y h)

theorem Scheme.bounded [Fintype X] (s : Scheme X Y n m) : Bounded (n+1+m) s.watch := by
  refine ⟨fun x => (s.watch_size x).trans (Nat.le_add_right _ _),?_⟩
  exact fun i => ⟨_,(s.limited i).trans (Nat.le_add_left _ _),
    fun x e => mem_filter.mpr ⟨mem_univ x,e⟩⟩

end
end Cut.MixMenu
