import Cut.WidthConstants

/-!
Applying uniform strip estimates at the suppressed skeleton of a tree.
All parameters in the bounds on demand are independent of every
subsequent threshold for the long chains.
-/

namespace Cut.Join.Grid.Width

open G57 Opening.Prepare

universe u

theorem prescribe_of_fixed
    (build : ∀ {D R m K J B E h g N W Q n : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
      {I : Initial L p K J B E h g N} (d : I.Placement W Q),
      Fixed D R K B h W Q J E g n →
        Strips I.u false D R (1280000000*h) (d.used false) ∧
        Strips I.u true D R (1280000000*h) (d.used true)) :
    Prescribe.{u} := by
  intro D R hD
  refine ⟨2,1280000000,1,by decide,by decide,?_⟩
  intro K hK
  obtain ⟨B,H,W,Q,J,E,g,n,hB,ok⟩ := choose hD hK R
  refine ⟨B,H,hB,?_⟩
  intro V _ T _ S m e _ hm h hh fit
  have cfg := ok h hh
  have grid := cfg.grid (S.shape e) (S.rooted e) hm
  have order : Fintype.card V = Fintype.card V - 1 + 1 := by
    have := S.order_eq e
    have : 0 < (S.lengths e).order := Nat.succ_pos _
    omega
  obtain ⟨I⟩ := prepare_both S e hm grid.bands grid.gap grid.wide order fit
  obtain ⟨d⟩ := I.placement grid
  exact ⟨I.k,I.d,I.upper,I.inner.copies.few,I.inner.copies.none.mp,layout d (build d cfg)⟩

#print axioms prescribe_of_fixed

end Cut.Join.Grid.Width
