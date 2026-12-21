import Cut.MixWeightEdgeIndices

/-! A representative and a known shift recover every live label.
Two different live positions of one pending path are already
distinct because the reserve rows are legal. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

open Windows MixRepair

variable {V J C W : Type*} {L : Layout V J C} {path : Bool}

theorem Windows.bias_agree (U : Windows L path W) (H : ℤ)
    {σ τ : W → Bool} {x : V} (b : U.Held σ x ↔ U.Held τ x) :
    U.bias H σ x = U.bias H τ x := by
  by_cases m : U.Inside x
  · obtain ⟨w,i,rfl⟩ := m
    simp only [U.held_slot] at b
    simp only [bias,U.owner_slot,b]
  simp [bias,U.owner_out m]

namespace Plan

variable [Fintype V] [DecidableEq V] [Fintype W] (P : Plan V J C W path)
variable {x y : V} {z : Result V W}

theorem realize_label (g : P.Legal z) (v : P.U.Live z.pending x) :
    z.label x = z.label (P.U.repr z.pending x) + P.U.bias P.d.H z.pending x := by
  by_cases b : P.U.Held z.pending x
  · obtain ⟨w,i,rfl,h⟩ := b
    obtain ⟨u,hu,t⟩ := g.anchor w h
    have r := v w i rfl h
    rw [P.U.repr_slot,if_pos h,t _ r,t _ (Or.inl rfl),
      ← P.D.endAt_eq P.K.valid r hu]
    simp only [bias,P.U.owner_slot,if_pos h]
    change Reserve.endAt P.d.H u.a i = u.a + Reserve.endAt P.d.H 0 i
    unfold Reserve.endAt
    split <;> simp
  rw [P.U.repr_zero _ (P.U.repr_self b),P.U.repr_self b,add_zero]

theorem different_labels (g : P.Legal z) (a : P.U.Live z.pending x) (b : P.U.Live z.pending y)
    (n : x ≠ y) (e : P.U.repr z.pending x = P.U.repr z.pending y) :
    z.label x ≠ z.label y := by
  obtain ⟨p,w,i,j,rfl,rfl,h,t,r⟩ := P.U.same_repr a b n e
  have ij : i.val ≠ j.val := fun d => n (congrArg (P.U.slot w) (Fin.ext d))
  obtain ⟨u,hu,f⟩ := g.anchor w h
  have v : MixRepair.Legal path (P.d.H-1) (u.assets path) := P.K.valid.legal u hu
  have k := v.labels
  have ab : u.a ≠ u.b := by
    simp [Row.assets,Asset.labels,p] at k
    exact k.1.1
  have ai : i.val = 0 ∨ i.val = 3 := by
    have d : arity path = 4 := if_pos p
    unfold retained at t
    omega
  have aj : j.val = 0 ∨ j.val = 3 := by
    have d : arity path = 4 := if_pos p
    unfold retained at r
    omega
  rw [f _ t,f _ r]
  rcases ai with ai|ai <;> rcases aj with aj|aj <;>
    first | omega | simp only [tuple,ai,aj]; exact ab | simp only [tuple,ai,aj]; exact Ne.symm ab

#print axioms realize_label
#print axioms different_labels
end Plan

end Cut.MixWeight
