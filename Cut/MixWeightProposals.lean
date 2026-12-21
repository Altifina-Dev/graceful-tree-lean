import Cut.MixWeightPendingTest
import Cut.MixWeightOutside

/-! A simultaneous proposal. Conditional on the common offsets, all
windows use independent corrected laws. The outside vertices keep
their original conditional joint law. A pending interior has no
label. Its disposable numerical coordinate is never requested. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

structure Proposal (V W : Type*) (path : Bool) where
  outer : V → ℤ
  windows : W → Outcome path

namespace Windows
variable {V J C W : Type*} {L : Layout V J C} {path : Bool} (U : Windows L path W)
variable {d : Draw} {D : Reserve path}

def owner (x : V) : Option (W × Pos path) :=
  if h : U.Inside x then some (h.choose,h.choose_spec.choose) else none

theorem owner_slot (w : W) (i : Pos path) : U.owner (U.slot w i) = some (w,i) := by
  have h : U.Inside (U.slot w i) := ⟨w,i,rfl⟩
  have k := U.inj h.choose_spec.choose_spec
  rw [owner,dif_pos h,k.2,k.1]

theorem owner_out {x : V} (h : ¬ U.Inside x) : U.owner x = none := dif_neg h

def value (H : ℤ) (z : Proposal V W path) (x : V) :=
  match U.owner x with
  | none => z.outer x
  | some (w,i) => Outcome.atPos H i (z.windows w)

def present (z : Proposal V W path) (x : V) :=
  match U.owner x with
  | none => True
  | some (w,i) => retained i ∨ (z.windows w).isLeft

theorem value_slot (H : ℤ) (z : Proposal V W path) (w : W) (i : Pos path) :
    U.value H z (U.slot w i) = Outcome.atPos H i (z.windows w) := by
  rw [value,U.owner_slot]

theorem value_out (H : ℤ) (z : Proposal V W path) {x : V} (h : ¬ U.Inside x) :
    U.value H z x = z.outer x := by rw [value,U.owner_out h]

def center (e : C → ℤ) (w : W) := e (L.comp (U.slot w (Reserve.first path)))

variable [Fintype W] [DecidableEq W] (K : Correction d D (Fintype.card W))

def choices (e : C → ℤ) := Pick.menus (fun w => K.law (U.center e w))

variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

def conditionalLaw (e : C → ℤ) :=
  (L.shiftedRaw d e).bind fun z => (U.choices K e).map (Proposal.mk z)

variable [Fintype C] [DecidableEq C]

def proposals := (Layout.steps d C).bind (U.conditionalLaw K)

theorem proposals_outer (f : (V → ℤ) → ℝ) :
    (U.proposals K).avg (fun z => f z.outer) = (L.place d).avg f := by
  simp only [proposals,conditionalLaw,Layout.place,Pick.Law.avg_bind,Pick.Law.avg_map,
    Pick.Law.avg_const]

theorem proposals_one (w : W) (f : Outcome path → ℝ) :
    (U.proposals K).avg (fun z => f (z.windows w)) =
      mean d.R (fun e => (K.law e).avg f) := by
  simp only [proposals,conditionalLaw,choices,Pick.Law.avg_bind,Pick.Law.avg_map,
    Pick.menus_single,Pick.Law.avg_const]
  unfold Layout.steps center
  rw [Pick.menus_single _ _ (fun e => (K.law e).avg f),offset_avg]

#print axioms proposals_one
end Windows

end Cut.MixWeight
