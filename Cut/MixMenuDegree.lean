import Cut.MixMenuMarks

/-!
For test incidence we need bounds in both directions. The rules
below also apply to objects that ask for several other objects
before inspecting the underlying menu coordinates.
-/

namespace Cut.MixMenu
open Finset
open scoped Classical
noncomputable section

variable {X Y Z : Type*}

def back [Fintype X] (q : X → Finset Y) (i : Y) :=
  univ.filter (fun x => i ∈ q x)

@[simp] theorem mem_back [Fintype X] {q : X → Finset Y} {i : Y} {x : X} :
    x ∈ back q i ↔ i ∈ q x := by simp [back]

structure Bounded (n : ℕ) (q : X → Finset Y) : Prop where
  size : ∀ x, (q x).card ≤ n
  cover : ∀ y, ∃ s : Finset X, s.card ≤ n ∧ ∀ x, y ∈ q x → x ∈ s

namespace Bounded

variable {n m : ℕ} {q : X → Finset Y} {f : Y → Finset Z}

theorem larger (h : Bounded n q) (e : n ≤ m) : Bounded m q := by
  refine ⟨fun x => (h.size x).trans e,?_⟩
  intro i
  obtain ⟨s,a,b⟩ := h.cover i
  exact ⟨s,a.trans e,b⟩

theorem rev [Fintype X] (h : Bounded n q) : Bounded n (back q) := by
  constructor
  · intro y
    obtain ⟨s,a,b⟩ := h.cover y
    exact (card_le_card (show back q y ⊆ s from fun x hx => b x (mem_back.mp hx))).trans a
  exact fun x => ⟨q x,h.size x,fun _ e => mem_back.mp e⟩

theorem compose [DecidableEq Z] (h : Bounded n q) (g : Bounded m f) :
    Bounded (n*m) (fun x => (q x).biUnion f) := by
  constructor
  · intro x
    exact (card_biUnion_le_card_mul _ _ _ (fun y _ => g.size y)).trans
      (Nat.mul_le_mul_right _ (h.size x))
  intro z
  obtain ⟨s,a,b⟩ := g.cover z
  choose t u v using h.cover
  refine ⟨s.biUnion t,?_,?_⟩
  · rw [mul_comm n m]
    exact (card_biUnion_le_card_mul _ _ _ (fun i _ => u i)).trans (Nat.mul_le_mul_right _ a)
  intro x hx
  obtain ⟨y,hy,hz⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨y,b y hz,v y x hy⟩

theorem mapped (h : Bounded n q) (e : Y ↪ Z) :
    Bounded n (fun x => (q x).map e) := by
  refine ⟨fun x => by simpa using h.size x,?_⟩
  intro z
  by_cases a : ∃ y, e y = z
  · obtain ⟨y,rfl⟩ := a
    obtain ⟨s,b,c⟩ := h.cover y
    exact ⟨s,b,fun x hx => c x (by simpa using hx)⟩
  exact ⟨∅,by simp,fun x hx => by
    obtain ⟨y,_,u⟩ := mem_map.mp hx
    exact (a ⟨y,u⟩).elim⟩

end Bounded
end
end Cut.MixMenu
