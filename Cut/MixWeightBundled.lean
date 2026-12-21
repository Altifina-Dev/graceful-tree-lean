import Cut.MixWeightRowTotals

/-! Sole supplier at zero in the copy case. Ordinary length
capacity must lose the full original mark, even if a pending
parent is restored or a row is later discarded. Transfer the
contact before the repair bound is applied. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def zeroEdge (w : W) := Edge.contact (P.first w) 0

def Bundled := ∀ w, P.zeroEdge w ∈ P.s

def billEvent (zero : Bool) (g : Edge V) (j : ℤ) (z : Result V W) :=
  P.edgeEvent g j z ∧ ¬ (zero = true ∧ ∃ w, g = P.zeroEdge w ∧ z.pending w = true)

theorem first_inj : Function.Injective P.first := fun _ _ e => (P.U.inj e).1

theorem zero_inj : Function.Injective P.zeroEdge := by
  intro u w e
  exact P.first_inj (Edge.contact.inj e).1

theorem first_held (σ : W → Bool) (w : W) :
    P.U.Held σ (P.first w) ↔ σ w = true := P.U.held_slot σ w _

theorem first_live (σ : W → Bool) (w : W) :
    P.U.Live σ (P.first w) := (P.U.live_slot σ w _).mpr (fun _ => Or.inl rfl)

theorem bundled_event (w : W) (j : ℤ) (z : Result V W) :
    P.billEvent true (P.zeroEdge w) j z ↔ P.labelEvent (P.first w) j z := by
  constructor
  · intro h
    refine ⟨fun g => h.2 ⟨rfl,w,rfl,(P.first_held _ _).mp g⟩,?_⟩
    exact (sub_zero _).symm.trans h.1.2
  intro h
  refine ⟨⟨P.first_live _ _,(sub_zero _).trans h.2⟩,?_⟩
  rintro ⟨_,u,e,t⟩
  have n := P.zero_inj e
  subst u
  exact h.1 ((P.first_held _ _).mpr t)

theorem transfer (w : W) (j : ℤ) (z : Proposal V W path) :
    P.U.ordinaryEdge P.d.H (hit j) (P.zeroEdge w) z =
      P.U.ordinaryVertex (hit j) (P.first w) z + Outcome.pending (hit j) (z.windows w) := by
  simp only [zeroEdge,first,ordinaryEdge,Edge.read,sub_zero,P.U.value_slot,
    ordinaryVertex,P.U.owner_slot]
  cases z.windows w with
  | inl t => simp only [Outcome.atPos,Outcome.full,Outcome.pending,add_zero]
  | inr a =>
    simp only [Outcome.atPos,Outcome.full,Outcome.pending,zero_add]
    rfl

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def originalBill (g : Edge V) (j : ℤ) :=
  if h : ∃ w, P.zeroEdge w = g then
    (P.U.proposals P.K).avg (P.U.ordinaryVertex (hit j) (P.first h.choose))
  else
    (P.U.proposals P.K).avg (P.U.ordinaryEdge P.d.H (hit j) g)

theorem original_zero (w : W) (j : ℤ) :
    P.originalBill (P.zeroEdge w) j =
      (P.U.proposals P.K).avg (P.U.ordinaryVertex (hit j) (P.first w)) := by
  have h : ∃ u, P.zeroEdge u = P.zeroEdge w := ⟨w,rfl⟩
  rw [originalBill,dif_pos h,P.zero_inj h.choose_spec]

theorem original_sum (b : P.Bundled) (j : ℤ) :
    ∑ g ∈ P.s, P.originalBill g j = P.U.lengthLoad P.K P.s j - P.D.mark j := by
  rw [lengthLoad,Pick.Law.avg_sum]
  have once : P.D.mark j = ∑ _ : Unit, P.D.mark j := by simp
  rw [once]
  apply changes P.K.many P.s (fun t => P.zeroEdge t.1)
  · intro a t e
    exact Prod.ext (P.zero_inj e) (Subsingleton.elim _ _)
  · exact fun t => b t.1
  · intro w _
    have eq := (P.U.proposals P.K).avg_congr (fun z _ => P.transfer w j z)
    rw [Pick.Law.avg_add,P.U.pending_one P.K w (hit j)] at eq
    dsimp only
    rw [P.original_zero,eq]
    unfold Reserve.mark
    ring
  intro g _ n
  exact dif_neg (fun h => by obtain ⟨w,e⟩ := h; exact n (w,()) e)

theorem billed_pointwise {g : Edge V} (h : g ∈ P.s) (j : ℤ) :
    prob P.repaired (P.billEvent true g j) ≤ P.originalBill g j + 4*P.increase := by
  by_cases b : ∃ w, P.zeroEdge w = g
  · obtain ⟨w,rfl⟩ := b
    rw [P.original_zero]
    apply le_trans _ (add_le_add le_rfl (show P.increase ≤ 4*P.increase by
      linarith [P.increase_nonneg]))
    apply le_trans _ (P.label_pointwise _ _)
    exact Event.mono _ (fun z _ m => (P.bundled_event w j z).mp m)
  rw [originalBill,dif_neg b]
  exact (Event.mono _ (fun _ _ m => m.1)).trans (P.edge_pointwise h j)

#print axioms original_sum
#print axioms billed_pointwise
end Plan

end Cut.MixWeight
