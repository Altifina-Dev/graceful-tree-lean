import Cut.MixOpenIntact

/-!
For a dispersed supply, every window contact with a given label
comes from copies of the corresponding site. With one supplier,
uniformity makes the window contacts either absent or all at zero.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case)
open scoped Classical
noncomputable section

def Suppliers {T : Tree} (F : Board T) (C : Finset T.V) (n : ℕ) :=
  (∀ x ∈ C, F.p (T.R.parent x) = 0) ∨ ∀ y, (T.down C y).card ≤ n

theorem Suppliers.sub {T : Tree} {F : Board T} {C B : Finset T.V} {n : ℕ}
    (h : Suppliers F C n) (s : B ⊆ C) : Suppliers F B n := by
  rcases h with z|small
  · exact .inl (fun _ m => z _ (s m))
  right
  intro y
  apply le_trans _ (small y)
  apply card_le_card
  intro x hx
  obtain ⟨a,b⟩ := T.mem_down.mp hx
  exact T.mem_down.mpr ⟨s a,b⟩

namespace Intact
variable {T : Tree} {F : Board T} {C U m : Finset T.V} {k w n : ℕ}
    {p : Fin k × (Fin k → Fin k)} {v : T.V → T.V} {r : Fin w → T.V}
    (h : Intact F m C U p) (e : Leaves T C v)
    (inj : Function.Injective r) (mem : ∀ i, r i ∈ C)
include h e inj mem

theorem limited (lab : Set.InjOn F.p F.P) (owners : Suppliers F C n) :
    Limited F (fun i => T.R.parent (v (r i))) n := by
  have cmp (i) (a) (hit : meets F (T.R.parent (v (r i))) a) :
      T.R.parent (v (r i)) = r i ∧ F.p (T.R.parent (r i)) = a := by
    obtain ⟨y,m,g,q⟩ := hit
    obtain ⟨same,rfl⟩ := h.touch (mem i) (e.parent _ (mem i)) m g
    exact ⟨same,q⟩
  rcases owners with z|small
  · rcases e.uniform with hv|hv
    · left
      intro i
      change meets F (T.R.parent (v (r i))) 0
      rw [hv _ (mem i)]
      have no : r i ≠ T.R.parent (r i) := fun eq =>
        disjoint_left.mp h.off (h.base (mem i)) (eq.symm ▸ h.site (mem i))
      exact ⟨_,h.site (mem i),T.neighbors.mpr ⟨no,.inl rfl⟩,z _ (mem i)⟩
    right
    intro a
    have empty : load F (fun i => T.R.parent (v (r i))) a = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact hv _ (mem i) (cmp i a (mem_filter.mp hi).2).1
    rw [empty,card_empty]
    omega
  right
  intro a
  let I := load F (fun i => T.R.parent (v (r i))) a
  by_cases some : I.Nonempty
  · obtain ⟨j,hj⟩ := some
    apply le_trans _ (small (T.R.parent (r j)))
    apply card_le_card_of_injOn r _ inj.injOn
    intro i hi
    have eq := lab (h.site (mem i)) (h.site (mem j))
      ((cmp i a (mem_filter.mp hi).2).2.trans (cmp j a (mem_filter.mp hj).2).2.symm)
    exact T.mem_down.mpr ⟨mem i,eq⟩
  change I.card ≤ n
  rw [not_nonempty_iff_eq_empty.mp some,card_empty]
  omega

theorem windows (lab : Set.InjOn F.p F.P) (owners : Suppliers F C n) :
    PairFamily F m w (k+1) n (fun i => v (r i)) := by
  refine ⟨fun i => e.leaf _ (mem i),?_,?_,?_,?_,by omega,h.limited e inj mem lab owners⟩
  · intro i
    exact ⟨h.free _ (mem i) (e.inside _ (mem i)),h.free _ (mem i) (e.parent _ (mem i))⟩
  · intro i j eq
    exact inj (h.one (mem i) (e.parent _ (mem i)) (mem j) (e.parent _ (mem j)) (.inl eq))
  · intro i j adj
    have same := inj (h.one (mem i) (e.parent _ (mem i)) (mem j) (e.parent _ (mem j)) (.inr adj))
    exact adj.ne (by rw [same])
  intro i
  exact h.deg (mem i) (e.parent _ (mem i))

end Intact

#print axioms Intact.windows

end
end Cut.MixOpen
