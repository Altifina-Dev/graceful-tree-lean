import Cut.MixPlaceLinked
import Cut.MixPlaceLaw
import Cut.MixPlaceRoster
import Cut.MixCloseModel

/-!
The choice of weights does not change adjacency, the order
of the components or the vertices used by pending windows.
-/

namespace Cut.MixPlace.Linked
open G57 MixSupply Slice MixWeight MixClose MixOpen Finset
open scoped Classical
noncomputable section

variable {T : Tree} {F : Board T} {H m : Finset T.V} {f : T.V → T.V}
    {path : Bool} {w n K : ℕ} {Q : Core ↥m (Option T.V) T.V (Fin w) path}

variable {M d k j u G b : ℕ} {Y : ℤ} {α τ ε ω γ : ℝ} {D : MixWeight.Reserve path}
    {R : Finset ↥m} (h : Linked F f Q n)
    (s : Q.Setup R (M+1) Y d k j u G b α τ ε ω γ
      (fixed T F.P F.p M) (charges T F.P F.p M) D)
include h

theorem model (r : Regular F H m f path K) : Model F m s.build M :=
  ⟨r.away,Subset.rfl,Subset.rfl,fun x y => (h.mobile x y).symm,h.touch,h.inside⟩

theorem same (x y : ↥m) (e : f x.val = f y.val) :
    s.build.L.comp x = s.build.L.comp y := by
  change Q.L.comp x = Q.L.comp y
  rw [h.component,h.component,e]

theorem supplies :
    ∃ zero : Bool, (zero = true → s.build.Bundled) ∧ MixPlace.Sparse s.build zero n := by
  rcases h.limited with lone|few
  · exact ⟨true,fun _ i => (h.touch _ _).mpr (lone i),by simp [MixPlace.Sparse]⟩
  refine ⟨false,by simp,fun _ a => ?_⟩
  apply le_trans _ (few a)
  refine card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,?_⟩
  exact (h.touch _ _).mp (mem_filter.mp hi).2

#print axioms model
#print axioms supplies

end
end Cut.MixPlace.Linked
