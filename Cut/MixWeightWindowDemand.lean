import Cut.MixWeightProposals

/-! Exact changes to the ordinary requests within a window.
Averaging over the component offset pays one equal share of
each projected reserve weight per window. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

theorem mean_mul (R : ℤ) (f : ℤ → ℝ) (c : ℝ) :
    mean R (fun e => f e * c) = mean R f * c := by
  rw [mean,mean,← sum_mul]
  ring

namespace Windows
variable {V J C W : Type*} {L : Layout V J C} {path : Bool} (U : Windows L path W)
variable (d : Draw) {D : Reserve path}
variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem initial_one (w : W) (i : Pos path) (f : ℤ → ℝ) :
    (L.place d).avg (fun z => f (z (U.slot w i))) =
      mean d.R (fun e => (d.entry e).avg f) := by
  simp only [Layout.place,Pick.Law.avg_bind,L.one_untouched d _ (U.untouched w i) f]
  rw [Layout.steps,Pick.menus_single _ _ (fun e => (d.entry e).avg f),offset_avg]

theorem initial_pair (w : W) {i j : Pos path} (ne : i ≠ j) (f : ℤ → ℤ → ℝ) :
    (L.place d).avg (fun z => f (z (U.slot w i)) (z (U.slot w j))) =
      mean d.R (fun e => (d.entry e).avg (fun a => (d.entry e).avg (f a))) := by
  have n : L.seed (U.slot w i) ≠ L.seed (U.slot w j) :=
    fun h => ne (U.inj (U.fresh w i _ h)).2
  simp only [Layout.place,Pick.Law.avg_bind,L.two_untouched d _ n (U.untouched w i)
    (U.untouched w j) f,U.same]
  rw [Layout.steps,
    Pick.menus_single _ _ (fun e => (d.entry e).avg (fun a => (d.entry e).avg (f a))),
    offset_avg]

variable {d} [Fintype W] [DecidableEq W] (K : Correction d D (Fintype.card W))

theorem pending_one (w : W) (f : ℤ → ℝ) :
    (U.proposals K).avg (fun z => Outcome.pending f (z.windows w)) =
      1/(Fintype.card W : ℝ) * D.rows (fun u => f u.a) := by
  rw [U.proposals_one K w (Outcome.pending f)]
  simp only [K.pending,mean_mul,K.scale_mean]

theorem pending_total (f : ℤ → ℝ) :
    (U.proposals K).avg (fun z => ∑ w, Outcome.pending f (z.windows w)) =
      D.rows (fun u => f u.a) := by
  rw [Pick.Law.avg_sum]
  simp only [U.pending_one K _ f,sum_const,card_univ,nsmul_eq_mul]
  have h : (0 : ℝ) < Fintype.card W := by exact_mod_cast K.many
  field_simp

theorem ordinary_label (w : W) (i : Pos path) (f : ℤ → ℝ) :
    (U.proposals K).avg (fun z => Outcome.full (fun t => f (t i)) (z.windows w)) =
      (L.place d).avg (fun z => f (z (U.slot w i))) -
      1/(Fintype.card W : ℝ) * D.rows (fun u => f (tuple path u i)) := by
  rw [U.proposals_one K w (Outcome.full (fun t => f (t i))),U.initial_one d w i f]
  simp only [K.full_label,mean_sub,mean_mul,K.scale_mean]

theorem ordinary_step (w : W) (i j : Pos path) (h : j.val = i.val+1) (f : ℤ → ℝ) :
    (U.proposals K).avg (fun z => Outcome.full (fun t => f (t j-t i)) (z.windows w)) =
      (L.place d).avg (fun z => f (z (U.slot w j)-z (U.slot w i))) -
      1/(Fintype.card W : ℝ) * D.rows (fun u => f (tuple path u j-tuple path u i)) := by
  have n : i ≠ j := by intro e; subst j; omega
  rw [U.proposals_one K w (Outcome.full (fun t => f (t j-t i))),
    U.initial_pair d w n (fun a b => f (b-a))]
  simp only [K.full_step _ i j h f,mean_sub,mean_mul,K.scale_mean]

#print axioms pending_total
#print axioms ordinary_label
#print axioms ordinary_step
end Windows

end Cut.MixWeight
