import Cut.MixOpenRank

/-!
The refined depth order satisfies all contact and path conditions,
independently of the eventual pending windows.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case Edge Layout Scheme Windows)
open scoped Classical
noncomputable section

namespace Pattern
variable {T : Tree} {F : Board T} {H m : Finset T.V} {f : T.V → T.V}
    {path : Bool} {K w D n l : ℕ} (a : Pattern F H m f path K w D n l)

theorem traversal (lab : Set.InjOn F.p F.P) :
    a.win.Traversal a.s (rank (T := T) (m := m)) := by
  refine ⟨fun _ _ e => Subtype.ext (serial_injective _ e),a.one,fun _ => a.prior,?_,?_,?_,
    a.distinct⟩
  · intro leaf i j hj
    have e := (a.temp.chain i j i (MixWeight.Reserve.first path)).mpr ⟨rfl,.inr hj.symm⟩
    have p := a.temp.parent leaf i j hj
    apply serial_lt
    change T.R.depth (a.u i (MixWeight.Reserve.first path)) < T.R.depth (a.u i j)
    rw [← p]
    exact T.R.fall _ (T.R.ne_root e.ne p)
  · intro i j h
    apply eq_empty_of_forall_notMem
    intro b hb
    obtain ⟨y,m,e,_⟩ := (a.touch _ _).mp (MixWeight.mem_contactsAt.mp hb)
    by_cases on : path = true
    · exact a.temp.clear on i j y m e
    have nr : ¬ retained j := by
      have := h.resolve_left on
      unfold MixWeight.retained
      exact fun q => q.elim (fun h => by omega) (fun u => on u.1)
    exact disjoint_left.mp a.regular.away (a.internal i j nr _ e) m
  intro on x
  rw [a.combined lab]
  exact (near_degree _ _ _).trans (a.regular.narrow on _ x.property)

end Pattern

#print axioms Pattern.traversal

end
end Cut.MixOpen
