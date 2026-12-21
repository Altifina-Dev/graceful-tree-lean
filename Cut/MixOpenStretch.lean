import Cut.MixOpenPieces

/-!
Windows and exchange vertices on mobile paths. The spare leaves
all have their parent in the original site set.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case)
open scoped Classical
noncomputable section

variable {T : Tree} {F : Board T} {m : Finset T.V} {w k n s : ℕ} {u : Fin s → ℕ → T.V}

def stretch (T : Tree) (u : Fin s → ℕ → T.V) (a : w ≤ s) (i : Fin w) (j : Pos true) :=
  u (Fin.castLE a i) (j.val+1)

namespace Pieces
variable (h : Pieces T m s u)
include h

theorem template (off : Disjoint m F.P) (a : w ≤ s) :
    Template F m true w 2 n (stretch T u a) := by
  have sm (j : Pos true) : j.val < 4 := j.isLt
  have low (j : Pos true) : j.val+1 < 9 := by have := sm j; omega
  have high (j : Pos true) := (low j).trans (show 9 < 10 by decide)
  have clear (i : Fin w) (j : Pos true) (y) (hy : y ∈ F.P)
      (e : T.G.Adj (stretch T u a i j) y) :=
    disjoint_left.mp off (h.neighborhood _ _ (by omega) (low j) _ e) hy
  refine ⟨fun _ j => (h.inside _ _ (high j)).1,?_,?_,by simp,?_,
    fun i j => (h.degree _ _ (high j)).le,fun _ => clear,
    Limited.none (fun i => clear i _)⟩
  · intro i j k l e
    obtain ⟨eq,r⟩ := h.inj _ _ (high j) _ _ (high l) e
    exact ⟨Fin.ext (congrArg (@Fin.val s) eq),Fin.ext (Nat.succ.inj r)⟩
  · intro i j k l
    unfold stretch
    rw [h.adjacent _ _ (by omega) (low j) _ _ (high l)]
    have eq : Fin.castLE a i = Fin.castLE a k ↔ i = k :=
      ⟨fun e => Fin.ext (congrArg (@Fin.val s) e),fun e => by rw [e]⟩
    rw [eq]
    unfold beside
    omega
  intro i j nr y e
  have zero : j.val ≠ 0 := fun p => nr (.inl p)
  have last : j.val+1 ≠ 4 := fun p => nr (.inr ⟨rfl,p⟩)
  have := sm j
  rcases (h.edge _ _ (by omega) (low j) y).mp e with e|e
  · refine ⟨⟨j.val-1,show j.val-1 < 4 by omega⟩,?_⟩
    exact e.trans (congrArg (u _) (show j.val+1-1 = j.val-1+1 by omega))
  exact ⟨⟨j.val+1,show j.val+1 < 4 by omega⟩,e⟩

end Pieces

#print axioms Pieces.template

end
end Cut.MixOpen
