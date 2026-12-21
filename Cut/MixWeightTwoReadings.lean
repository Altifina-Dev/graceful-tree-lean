import Cut.MixWeightObserve
import Cut.MixWeightRepairedPins

/-! Joint numerical bounds on repaired outcomes. It suffices to
split by pending status on the at most four incident vertices. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def jointCost (c : ℝ) := 16 * (36*(12*c)^4/(P.d.H : ℝ)^2)

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem readings {c : ℝ} (b : Rate P.d P.D (Fintype.card W) c)
    {a t : Reading V} (ma : P.existsAt a) (mt : P.existsAt t) (j k : ℤ)
    (F : Result V W → Prop)
    (ok : ∀ z ∈ P.repaired.supp, F z →
      P.event j z a ∧ P.event k z t ∧ a.scope P.U z.pending ≠ t.scope P.U z.pending) :
    prob P.repaired F ≤ P.jointCost c := by
  let s := a.source ∪ t.source
  let G (u : Finset V) (z : Result V W) :=
    F z ∧ ∀ x ∈ s, P.U.Held z.pending x ↔ x ∈ u
  have g : s.card ≤ 4 := (card_union_le _ _).trans (Nat.add_le_add a.size t.size)
  have size : (s.powerset.card : ℝ) ≤ 16 := by
    have d : 2^s.card ≤ (16 : ℕ) := (Nat.pow_le_pow_right (by decide : 0 < 2) g).trans (by decide)
    rw [card_powerset]
    exact_mod_cast d
  apply le_trans _ (mul_le_mul_of_nonneg_right size
    (by positivity : 0 ≤ 36*(12*c)^4/(P.d.H : ℝ)^2))
  apply Event.many P.repaired s.powerset G
  · intro z _ h
    exact ⟨_,mem_powerset.mpr (filter_subset (P.U.Held z.pending) s),h,
      fun x hx => by simp [hx]⟩
  intro u _
  by_cases e : ∃ z ∈ P.repaired.supp, G u z
  · obtain ⟨z,hz,h⟩ := e
    have ne : (P.pin z.pending j a).scope ≠ (P.pin z.pending k t).scope := by
      rw [P.pin_scope,P.pin_scope]
      exact (ok z hz h.1).2.2
    apply le_trans _ (P.repaired_pins b _ _ ne)
    apply Event.mono
    intro y hy r
    have m (x : V) (hx : x ∈ s) :=
      (h.2 x hx).trans (r.2 x hx).symm
    rw [P.pin_agree j a (fun x hx => m x (mem_union_left _ hx)),
      P.pin_agree k t (fun x hx => m x (mem_union_right _ hx))]
    have legal := P.repaired_legal hy
    obtain ⟨A,T,_⟩ := ok y hy r.1
    refine ⟨?_,P.pin_holds legal ma A,P.pin_holds legal mt T⟩
    rw [P.pin_scope,P.pin_scope]
    intro x hx
    rcases mem_union.mp hx with d|d <;> obtain ⟨v,_,rfl⟩ := mem_image.mp d <;>
      exact P.U.repr_repr _ _
  apply Pick.Law.avg_le
  intro z hz
  rw [MixMenu.hit_false (fun h => e ⟨z,hz,h⟩)]
  positivity

#print axioms readings
end Plan

end Cut.MixWeight
