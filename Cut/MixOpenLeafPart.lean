import Cut.MixOpenPivot

/-!
For leaf windows the mobile vertices are all those outside the
opening region, sites and one possible held component. An edge
to the opening region is a contact precisely when it meets a site.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open scoped Classical
noncomputable section

variable {T : Tree} {H P J V m L : Finset T.V} {q : T.V → ℤ}
    {X S M Z K Δ d : ℕ} {f : T.V → T.V}
    {A : ℕ → Finset T.V} {z : ℕ → T.V → ℤ}

def freePart (H J : Finset T.V) (f : T.V → T.V) (V : Finset T.V) :=
  (H ∪ J ∪ hold (T := T) H f V)ᶜ

theorem free_mem {x : T.V} :
    x ∈ freePart (T := T) H J f V ↔ x ∉ H ∧ x ∉ J ∧ x ∉ hold (T := T) H f V := by
  simp only [freePart,mem_compl,mem_union,not_or,and_assoc]

structure Layer (T : Tree) (H P J L : Finset T.V)
    (S Δ : ℕ) (A : ℕ → Finset T.V) : Prop where
  inside : L ⊆ J \ P
  degrees : ∀ x ∈ L, T.G.degree x ≤ Δ
  touch : ∀ x ∈ J, x ∉ P → x ∉ L → ∀ y, T.G.Adj x y → y ∈ J ∨ y ∈ H
  grow : ∀ x, x ∉ P → x ∉ L →
    (near T.R (P ∪ L ∪ allOffers S A ∪ early T x) x).card ≤ 3

theorem leaf_part (sites : H ⊆ P) (closed : Closed T.R H) (split : Split T.R H f K)
    (placed : P ⊆ H ∪ J) (guard : Guard T H P J S A) (menu : Menu T P q M S Z A z)
    (h : Layer T H P J L S Δ A)
    (dis : Disjoint V (P ∪ J)) (par : Saved (⟨P,q⟩ : Board T) false X d V) :
    let m := freePart (T := T) H J f V
    Regular (⟨P,q⟩ : Board T) H m f false K ∧
    Later (⟨P,q⟩ : Board T) false X S Δ d A m L V := by
  intro m
  have no (x) (hx : x ∈ m) : x ∉ P ∧ x ∉ J := by
    obtain ⟨a,b,_⟩ := free_mem.mp hx
    exact ⟨fun g => (mem_union.mp (placed g)).elim a b,b⟩
  have sub (x) (hx : x ∈ L) := mem_sdiff.mp (h.inside hx)
  have cut : H ⊆ mᶜ := fun x hx => mem_compl.mpr (fun hi => (free_mem.mp hi).1 hx)
  refine ⟨⟨sites,closed,disjoint_left.mpr (fun x hx => (no x hx).1),
    split.more cut,?_,by simp⟩,⟨?_,?_,?_,?_,by simp,h.degrees,?_,par⟩⟩
  · intro x hx y hy e
    by_contra n
    exact (guard.placed y hy n x e.symm).elim (no x hx).1 (no x hx).2
  · apply disjoint_left.mpr
    intro x hx g
    exact (mem_union.mp g).elim (sub x hx).2 fun hm => (no _ hm).2 (sub x hx).1
  · have off : Disjoint V H := dis.mono_right (sites.trans subset_union_left)
    apply disjoint_left.mpr
    intro x hx g
    rcases mem_union.mp g with e|e
    · rcases mem_union.mp e with m|m
      · exact disjoint_left.mp dis hx (mem_union_left _ m)
      exact (free_mem.mp m).2.2 (hold_member off hx)
    exact disjoint_left.mp dis hx (mem_union_right _ (sub x e).1)
  · intro j hj
    apply disjoint_left.mpr
    intro x hx g
    have inJ := guard.offers j hj hx
    rcases mem_union.mp g with e|e
    · exact (mem_union.mp e).elim (menu.free j hj x hx) fun hm => (no _ hm).2 inJ
    exact disjoint_left.mp dis e (mem_union_right _ inJ)
  · intro j hj x hx y hy e
    exact (guard.free j hj x hx y e).elim (no y hy).1 (no y hy).2
  intro x hx hl _
  refine .inr ⟨?_,h.grow x hx hl⟩
  intro y hy e
  obtain ⟨u,v,b⟩ := free_mem.mp hy
  exact free_mem.mpr ⟨fun h => hx (sites h),
    fun hj => (h.touch x hj hx hl y e).elim v u,fun g => b (hold_step split g u e)⟩

#print axioms leaf_part

end
end Cut.MixOpen
