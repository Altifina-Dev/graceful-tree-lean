import Cut.MixWeightProposals

/-! Outside edges see the same full distribution, including an
edge with one endpoint at a retained position of a pending window. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Windows
variable {V J C W : Type*} {L : Layout V J C} {path : Bool} (U : Windows L path W)
variable {d : Draw} {D : Reserve path}
variable [Fintype W] [DecidableEq W] (K : Correction d D (Fintype.card W))
variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

theorem retained_cond (e : C → ℤ) (w : W) {i : Pos path} (r : retained i) (f : ℤ → ℝ) :
    (U.conditionalLaw K e).avg (fun z => f (U.value d.H z (U.slot w i))) =
      (L.shiftedRaw d e).avg (fun z => f (z (U.slot w i))) := by
  simp only [U.value_slot,conditionalLaw,choices,Pick.Law.avg_bind,Pick.Law.avg_map,
    Pick.menus_single _ w (fun x => f (Outcome.atPos d.H i x)),K.retain _ r f,
    Pick.Law.avg_const,L.one_untouched d _ (U.untouched w i) f,U.same,center]

theorem retained_pair (e : C → ℤ) (w : W) {i : Pos path} (r : retained i)
    {y : V} (out : ¬ U.Inside y) (a : L.role y = none) (f : ℤ → ℤ → ℝ) :
    (U.conditionalLaw K e).avg (fun z => f (U.value d.H z (U.slot w i)) (U.value d.H z y)) =
      (L.shiftedRaw d e).avg (fun z => f (z (U.slot w i)) (z y)) := by
  have ne : L.seed (U.slot w i) ≠ L.seed y := fun eq => out ⟨w,i,U.fresh w i y eq⟩
  have h (z : V → ℤ) :
      (U.choices K e).avg (fun t => f (Outcome.atPos d.H i (t w)) (z y)) =
        (d.entry (U.center e w)).avg (fun u => f u (z y)) := by
    rw [choices,Pick.menus_single _ w (fun x => f (Outcome.atPos d.H i x) (z y))]
    exact K.retain _ r (fun u => f u (z y))
  simp only [U.value_slot,U.value_out _ _ out,conditionalLaw,Pick.Law.avg_bind,
    Pick.Law.avg_map,h,L.two_untouched d _ ne (U.untouched w i) a f]
  rw [avg_exchange _ _ (fun (z : V → ℤ) u => f u (z y))]
  simp only [L.one_untouched d _ a,center,U.same]

def External : Edge V → Prop
  | .mobile x y => ¬ U.Inside x ∨ ¬ U.Inside y
  | .contact _ _ => True

omit [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] in
theorem linked_retained {w : W} {i : Pos path} {y : V} (r : U.Linked w i y)
    (out : ¬ U.Inside y) : retained i := by
  rcases r with ⟨j,_,e⟩|⟨a,_⟩
  · exact (out ⟨w,j,e⟩).elim
  exact a

theorem external_cond (e : C → ℤ) {g : Edge V}
    (m : L.Admissible g) (r : U.Respects g) (ext : U.External g) (f : ℤ → ℝ) :
    (U.conditionalLaw K e).avg (fun z => f (g.read (U.value d.H z))) =
      (L.shiftedRaw d e).avg (fun z => f (g.read z)) := by
  cases g with
  | contact x a =>
    by_cases h : U.Inside x
    · obtain ⟨w,i,rfl⟩ := h
      exact U.retained_cond K e w (r w i rfl) (fun u => f (u-a))
    simp only [Edge.read,U.value_out _ _ h,conditionalLaw,Pick.Law.avg_bind,
      Pick.Law.avg_map,Pick.Law.avg_const]
  | mobile x y =>
    by_cases h : U.Inside x
    · have out := Or.resolve_left ext (not_not.mpr h)
      obtain ⟨w,i,rfl⟩ := h
      exact U.retained_pair K e w (U.linked_retained (r.1 w i rfl) out)
        out m.2.2.1 (fun u v => f |v-u|)
    by_cases t : U.Inside y
    · obtain ⟨w,i,rfl⟩ := t
      have ne : L.seed x ≠ L.seed (U.slot w i) :=
        fun eq => h ⟨w,i,U.fresh w i x eq.symm⟩
      have a : L.role x = none := by simpa only [if_neg ne] using m.2.2.2
      exact U.retained_pair K e w (U.linked_retained (r.2 w i rfl) h)
        h a (fun u v => f |u-v|)
    simp only [Edge.read,U.value_out _ _ h,U.value_out _ _ t,conditionalLaw,
      Pick.Law.avg_bind,Pick.Law.avg_map,Pick.Law.avg_const]

variable [Fintype C] [DecidableEq C]

theorem external {g : Edge V} (m : L.Admissible g) (r : U.Respects g) (ext : U.External g)
    (f : ℤ → ℝ) :
    (U.proposals K).avg (fun z => f (g.read (U.value d.H z))) =
      (L.place d).avg (fun z => f (g.read z)) := by
  simp only [proposals,Layout.place,Pick.Law.avg_bind,U.external_cond K _ m r ext f]

#print axioms external
end Windows

end Cut.MixWeight
