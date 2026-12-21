import Cut.MixSupplyShift
import Cut.MixSupplyWindows

/-!
For any prescribed branch count the lower bound on path length is
fixed first. The degree bound and the supply fraction may then
depend on the length. The position 2L is the extra neighbor.
-/

namespace Cut.MixSupply
open Filter Finset
open scoped Classical

namespace Tree
variable {T : Tree} {H : Finset T.V} {B L D : ℕ}

structure Routes (T : Tree) (H : Finset T.V) (B L D : ℕ) (s : Finset T.V) : Prop where
  good : ∀ x ∈ s, T.Route H B L D x
  apart : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
    ∀ i ≤ 2*L, ∀ j ≤ 2*L, ¬ T.Reach 10 (T.up x i) (T.up y j)

theorem shift_routes {k : ℕ} (root : T.R.root ∈ H) (wide : 20*k < L)
    (s : Finset T.V) (sep : T.Separated (4*L+12) s)
    (rich : ∀ x ∈ s, T.Upstream (2*B+1) k x ∧ T.Clear H D (4*L+12) x) :
    ∃ p : Finset T.V, p.card = s.card ∧ T.Routes H B L D p := by
  choose! d le early using fun x hx => (rich x hx).1.early wide
  let f (x : T.V) := T.up x (d x)
  have short (x : T.V) (hx : x ∈ s) (i : ℕ) (hi : i ≤ 2*L) :
      T.Reach (2*L+1) x (T.up (f x) i) := by
    unfold f
    rw [T.up_add]
    exact (T.up_reach x _).extend (by have := le x hx; omega)
  have force (x : T.V) (hx : x ∈ s) (y : T.V) (hy : y ∈ s) (i : ℕ) (hi : i ≤ 2*L)
      (j : ℕ) (hj : j ≤ 2*L) (e : T.Reach 10 (T.up (f x) i) (T.up (f y) j)) : x = y :=
    sep x hx y hy ((((short x hx i hi).append e).append
      (short y hy j hj).flip).extend (by omega))
  have inj : Set.InjOn f (s : Set T.V) := by
    intro x hx y hy eq
    refine force x hx y hy 0 (by omega) 0 (by omega) ?_
    rw [eq]
    exact .self _ _ _
  refine ⟨s.image f,card_image_of_injOn inj,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact route root (rich x hx).2 (le x hx) (early x hx)
  intro x hx y hy ne i hi j hj e
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact ne (congrArg f (force u hu v hv i hi j hj e))

end Tree

structure Forest (T : Family) (H : Sets T) : Prop extends Windows T H where
  sparse : Sparse T H
  routes : ∀ B : ℕ, ∃ l : ℕ, ∀ L ≥ l, ∃ (D : ℕ) (s : Sets T),
    Linear (orders T) (fun i => (s i).card) ∧ ∀ i, (T i).Routes (H i) B L D (s i)

theorem forest {T : Family} {H : Sets T} (a : Mixed T) (h : Sparse T H) : Forest T H := by
  refine ⟨windows a h,h,?_⟩
  intro B
  obtain ⟨k,s,many,rich⟩ := h.upstream a (2*B+1)
    (fun i => (T i).branches (H i)) h.branches (fun _ => Subset.rfl)
  refine ⟨20*k+1,?_⟩
  intro L hl
  have zone : ∀ i, ∀ x ∈ s i, (T i).Zone (H i) x := by
    intro i x hx
    obtain ⟨c,out,_⟩ := (T i).mem_branches.mp (rich i x hx).1
    exact ⟨out,.inl c⟩
  obtain ⟨D,v,lin,clean⟩ := h.clear a s many zone (4*L+12)
  obtain ⟨u,large,sep⟩ := separate (s := v) (H := H) (r := 4*L+12) (D := D) lin
    (fun i x hx => (clean i x hx).2)
  choose p size good using fun i => Tree.shift_routes (B := B) (D := D)
    (h.root i) hl (u i) (sep i).2 (fun x hx =>
      ⟨(rich i x (clean i x ((sep i).1 hx)).1).2,(clean i x ((sep i).1 hx)).2⟩)
  exact ⟨D,p,large.mono (Eventually.of_forall fun i => (size i).ge),good⟩

#print axioms forest

end Cut.MixSupply
