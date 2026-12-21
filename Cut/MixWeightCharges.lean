import Cut.MixWeightWindowDemand
import Mathlib.Data.Fintype.BigOperators

/-! Aggregate ordinary requests by summing the exact changes over
the disjoint windows. The formula works for arbitrary test functions. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

theorem changes {A I W : Type*} [DecidableEq A] [Fintype W] [Fintype I]
    (many : 0 < Fintype.card W) (s : Finset A) (idx : W × I → A)
    (inj : Function.Injective idx) (inside : ∀ t, idx t ∈ s)
    (old new : A → ℝ) (cost : I → ℝ)
    (on : ∀ w i, new (idx (w,i)) = old (idx (w,i)) - 1/(Fintype.card W : ℝ) * cost i)
    (off : ∀ x ∈ s, (∀ t, idx t ≠ x) → new x = old x) :
    ∑ x ∈ s, new x = (∑ x ∈ s, old x) - ∑ i, cost i := by
  let t := univ.image idx
  have b : t ⊆ s := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact inside i
  have delta : ∑ x ∈ s, (old x - new x) = ∑ i, cost i := by
    rw [← sum_subset b]
    · rw [sum_image inj.injOn,Fintype.sum_prod_type]
      simp only [on,sub_sub_cancel,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
      have h : (0 : ℝ) < Fintype.card W := by exact_mod_cast many
      field_simp
    intro x hx n
    exact sub_eq_zero.mpr (off _ hx (fun i e => n (e ▸ mem_image_of_mem idx (mem_univ i)))).symm
  rw [sum_sub_distrib] at delta
  linarith

variable {V J C W : Type*} {L : Layout V J C} {path : Bool} {d : Draw} {D : Reserve path}

namespace Windows
variable (U : Windows L path W)

def ordinaryVertex (f : ℤ → ℝ) (x : V) (z : Proposal V W path) :=
  match U.owner x with
  | none => f (z.outer x)
  | some (w,i) => Outcome.full (fun t => f (t i)) (z.windows w)

variable [Fintype W] [DecidableEq W] (K : Correction d D (Fintype.card W))
variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem label_change (f : ℤ → ℝ) :
    (U.proposals K).avg (fun z => ∑ x, U.ordinaryVertex f x z) =
      (L.place d).avg (fun z => ∑ x, f (z x)) -
      ∑ i : Pos path, D.rows (fun u => f (tuple path u i)) := by
  rw [Pick.Law.avg_sum,Pick.Law.avg_sum]
  apply changes K.many univ (fun t => U.slot t.1 t.2)
  · intro a b h
    exact Prod.ext (U.inj h).1 (U.inj h).2
  · exact fun _ => mem_univ _
  · intro w i
    simp only [ordinaryVertex,U.owner_slot]
    exact U.ordinary_label K w i f
  intro x _ no
  have n : ¬ U.Inside x := by
    rintro ⟨w,i,h⟩
    exact no (w,i) h
  simp only [ordinaryVertex,U.owner_out n]
  exact U.proposals_outer K (fun z => f (z x))

#print axioms label_change
end Windows

end Cut.MixWeight
