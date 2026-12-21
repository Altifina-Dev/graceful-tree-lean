import Cut.MixOpenForestPools

/-!
Pack ten-vertex mobile fragments. Positions one through four
form a possible window and position eight is available as a
degree-two exchange vertex, even in a fragment used for a window.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case)
open scoped Classical
noncomputable section

structure Pieces (T : Tree) (m : Finset T.V) (s : ℕ) (u : Fin s → ℕ → T.V) : Prop where
  inside : ∀ i j, j < 10 → u i j ∈ m ∧ u i j ∈ T.lane
  inj : ∀ i j, j < 10 → ∀ k l, l < 10 → u i j = u k l → i = k ∧ j = l
  edge : ∀ i j, 0 < j → j < 9 → ∀ y, T.G.Adj (u i j) y ↔
    y = u i (j-1) ∨ y = u i (j+1)

variable {T : Tree} {F : Board T} {m : Finset T.V} {w k n s : ℕ} {u : Fin s → ℕ → T.V}

theorem pieces (long : 10*(s+(mᶜ).card+1+T.sites.card) ≤ T.lane.card) :
    ∃ u, Pieces T m s u := by
  let t := s+(mᶜ).card
  obtain ⟨v,h⟩ := fragments (n := t) (by decide : 2 ≤ 10) long
  let Clash (x : T.V) (i : ℕ) := ∃ j < 10, v i j = x
  let bad (x : T.V) := (range t).filter (Clash x)
  have one (x : T.V) : (bad x).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi k hk
    obtain ⟨m,j,hj,rfl⟩ := mem_filter.mp hi
    obtain ⟨a,l,hl,e⟩ := mem_filter.mp hk
    exact (h.unique i (mem_range.mp m).le j hj k (mem_range.mp a).le l hl e.symm).1
  have count : Fintype.card (Fin s) ≤ (range t \ (mᶜ).biUnion bad).card := by
    have low := card_biUnion_le_card_mul mᶜ bad 1 (fun _ _ => one _)
    have cmp := le_card_sdiff ((mᶜ).biUnion bad) (range t)
    rw [mul_one] at low
    rw [card_range] at cmp
    rw [Fintype.card_fin]
    unfold t at *
    omega
  obtain ⟨f,inj,mem⟩ := take_indices count
  have sm (i) := mem_range.mp (mem_sdiff.mp (mem i)).1
  refine ⟨fun i => v (f i),?_,?_,?_⟩
  · intro i j hj
    refine ⟨?_,(mem_sdiff.mp (h.free _ (sm i).le j hj)).1⟩
    by_contra n
    exact (mem_sdiff.mp (mem i)).2 (mem_biUnion.mpr
      ⟨_,mem_compl.mpr n,mem_filter.mpr ⟨mem_range.mpr (sm i),_,hj,rfl⟩⟩)
  · intro i j hj k l hl e
    obtain ⟨a,b⟩ := h.unique _ (sm i).le _ hj _ (sm k).le _ hl e
    exact ⟨inj a,b⟩
  intro i j a b
  exact h.line _ (sm i).le j a (by omega)

namespace Pieces
variable (h : Pieces T m s u)
include h

theorem degree (i j) (b : j < 10) : T.G.degree (u i j) = 2 :=
  (T.path_degree (h.inside i j b).2).1

theorem adjacent (i j) (a : 0 < j) (b : j < 9) (k l) (d : l < 10) :
    T.G.Adj (u i j) (u k l) ↔ i = k ∧ beside j l := by
  rw [h.edge _ _ a b]
  constructor
  · rintro (e|e)
    · obtain ⟨eq,r⟩ := h.inj _ _ d _ _ (by omega : j-1 < 10) e
      exact ⟨eq.symm,.inr (by omega)⟩
    obtain ⟨eq,r⟩ := h.inj _ _ d _ _ (by omega : j+1 < 10) e
    exact ⟨eq.symm,.inl r.symm⟩
  rintro ⟨rfl,s|s⟩
  · exact .inr (by rw [s])
  exact .inl (by rw [show j-1 = l by omega])

theorem neighborhood (i j) (a : 0 < j) (b : j < 9) (x) (e : T.G.Adj (u i j) x) :
    x ∈ m := by
  rcases (h.edge _ _ a b _).mp e with rfl|rfl <;> exact (h.inside _ _ (by omega)).1

end Pieces

#print axioms pieces
#print axioms Pieces.adjacent

end
end Cut.MixOpen
