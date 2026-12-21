import Cut.MixWeightEdgeCharges

/-! The projected length load vanishes strictly above the reserve
interval. The first coordinate of a leaf window at site zero can
also pay for its contact whenever the window is pending. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

open MixRepair

variable {V J C W : Type*} {L : Layout V J C} {path : Bool} {d : Draw} {D : Reserve path}

namespace Reserve

theorem rows_nonneg {H : ℤ} {b : ℝ} (v : D.Valid H b) {f : Row → ℝ} (p : ∀ u, 0 ≤ f u) :
    0 ≤ D.rows f := by
  have t (l : List Row) : 0 ≤ (l.map f).sum := by
    refine List.sum_nonneg ?_
    intro x h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    exact p u
  exact add_nonneg (mul_nonneg (add_nonneg v.pos v.extra) (t _)) (mul_nonneg v.pos (t _))

theorem step_asset (i : Step path) (u : Row) :
    Asset.length |tuple path u i.val.2-tuple path u i.val.1| ∈ u.assets path := by
  have h := i.2
  have b := i.val.2.isLt
  have l : i.val.2.val < arity path := b
  cases path with
  | false =>
    have e : i.val.1.val = 0 := by change i.val.2.val < 2 at l; omega
    simp [tuple,h,e,Row.assets]
  | true =>
    have e : i.val.1.val = 0 ∨ i.val.1.val = 1 ∨ i.val.1.val = 2 := by
      change i.val.2.val < 4 at l
      omega
    rcases e with e|e|e <;> simp [tuple,h,e,Row.assets]

theorem step_zero {H j : ℤ} {b : ℝ} (v : D.Valid H b) (hi : 4*(H-1) < 5*j) :
    Windows.stepLoss D (hit j) = 0 := by
  apply sum_eq_zero
  intro i _
  apply Eq.trans _ D.rows_zero
  refine D.rows_congr ?_
  intro u m
  have g : Legal path (H-1) (u.assets path) := v.legal u m
  have a := g.allowed _ (step_asset i u)
  rw [Asset.Allowed] at a
  exact if_neg (by omega)

end Reserve

namespace Windows
variable (U : Windows L false W) (H : ℤ)

theorem zero_site (w : W) (f : ℤ → ℝ) (z : Proposal V W false) :
    U.ordinaryEdge H f (.contact (U.slot w (Reserve.first false)) 0) z =
      U.ordinaryVertex f (U.slot w (Reserve.first false)) z +
      Outcome.pending f (z.windows w) := by
  simp only [ordinaryEdge,Edge.read,sub_zero,U.value_slot,ordinaryVertex,U.owner_slot]
  cases z.windows w with
  | inl t => simp only [Outcome.atPos,Outcome.full,Outcome.pending,add_zero]
  | inr a =>
    simp only [Outcome.atPos,Outcome.full,Outcome.pending,zero_add]
    rfl

#print axioms zero_site
end Windows

end Cut.MixWeight
