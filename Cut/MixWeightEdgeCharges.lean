import Cut.MixWeightLinks
import Cut.MixWeightCharges

/-! Ordinary length requests count complete window interiors and
all exterior edges. The zero-site leaf convention can be handled
by a further transfer to the pending anchor. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Windows
variable {V J C W : Type*} {L : Layout V J C} {path : Bool} (U : Windows L path W)
variable {d : Draw} {D : Reserve path}

def ordinaryEdge (H : ℤ) (f : ℤ → ℝ) (g : Edge V) (z : Proposal V W path) :=
  match g with
  | .mobile x y =>
    match U.owner x, U.owner y with
    | some (w,i), some (_,j) => Outcome.full (fun t => f |t j-t i|) (z.windows w)
    | _, _ => f (g.read (U.value H z))
  | .contact _ _ => f (g.read (U.value H z))

theorem ordinary_out (H : ℤ) (f : ℤ → ℝ) {g : Edge V} (out : U.External g)
    (z : Proposal V W path) :
    U.ordinaryEdge H f g z = f (g.read (U.value H z)) := by
  cases g with
  | contact _ _ => rfl
  | mobile x y =>
    rcases out with hx|hy
    · simp [ordinaryEdge,U.owner_out hx]
    cases h : U.owner x <;> simp [ordinaryEdge,h,U.owner_out hy]

variable [DecidableEq V] (s : Finset (Edge V))

theorem ordinary_link (H : ℤ) (f : ℤ → ℝ) (t : W × Step path) (z : Proposal V W path) :
    U.ordinaryEdge H f (U.link s t) z =
      Outcome.full (fun a => f |a t.2.val.2-a t.2.val.1|) (z.windows t.1) := by
  rcases U.link_cases s t with e|e
  · simp only [e,ordinaryEdge,U.owner_slot]
  simp only [e,ordinaryEdge,U.owner_slot]
  exact congrArg (fun g => Outcome.full g (z.windows t.1)) (funext fun a =>
    congrArg f (abs_sub_comm _ _))

variable [Fintype W] [DecidableEq W] (K : Correction d D (Fintype.card W))
variable [Fintype V] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def stepLoss (D : Reserve path) (f : ℤ → ℝ) :=
  ∑ i : Step path,
    D.rows (fun u => f |tuple path u i.val.2-tuple path u i.val.1|)

theorem edge_change (h : U.Fits s) (a : ∀ g ∈ s, L.Admissible g) (f : ℤ → ℝ) :
    (U.proposals K).avg (fun z => ∑ g ∈ s, U.ordinaryEdge d.H f g z) =
      (L.place d).avg (fun z => ∑ g ∈ s, f (g.read z)) - stepLoss D f := by
  rw [Pick.Law.avg_sum,Pick.Law.avg_sum,stepLoss]
  apply changes K.many s (U.link s) (U.link_inj s) (U.link_mem s h)
  · intro w i
    simp only [U.ordinary_link s,U.link_read s]
    exact U.ordinary_step K w _ _ i.property (fun x => f |x|)
  intro g hg n
  have out := U.off_link s h hg n
  simp only [U.ordinary_out d.H f out]
  exact U.external K (a _ hg) (h.respect _ hg) out f

#print axioms edge_change
end Windows

end Cut.MixWeight
