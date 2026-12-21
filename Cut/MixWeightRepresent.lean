import Cut.MixWeightRepaired

/-! A pending window has just one numerical representative. Other
mobile vertices represent themselves. Every represented coordinate
is live and the pending anchor shift is zero at its representative. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Windows

variable {V J C W : Type*} {L : Layout V J C} {path : Bool} (U : Windows L path W)

def readIndex (a : V → Prop) (x : V) : Index V W path :=
  match U.owner x with
  | none => .inl x
  | some (w,i) => .inr ⟨w,if a x then none else some i⟩

theorem readIndex_eq (σ : W → Bool) (x : V) : U.readIndex (U.Held σ) x = U.index σ x := by
  by_cases b : U.Inside x
  · obtain ⟨w,i,rfl⟩ := b
    simp only [readIndex,index,U.owner_slot,U.held_slot]
  simp only [readIndex,index,U.owner_out b]

theorem repr_slot (σ : W → Bool) (w : W) (i : Pos path) :
    U.repr σ (U.slot w i) =
      if σ w then U.slot w (Reserve.first path) else U.slot w i := by
  cases b : σ w <;> simp only [repr,index,U.owner_slot,b,Bool.false_eq_true,if_false,
    if_true,resolve]

theorem repr_out (σ : W → Bool) {x : V} (b : ¬ U.Inside x) : U.repr σ x = x := by
  simp only [repr,index,U.owner_out b,resolve]

theorem repr_self {σ : W → Bool} {x : V} (n : ¬ U.Held σ x) : U.repr σ x = x := by
  by_cases b : U.Inside x
  · obtain ⟨w,i,rfl⟩ := b
    rw [U.held_slot] at n
    rw [U.repr_slot,if_neg n]
  exact U.repr_out σ b

theorem repr_repr (σ : W → Bool) (x : V) : U.repr σ (U.repr σ x) = U.repr σ x := by
  by_cases b : U.Inside x
  · obtain ⟨w,i,rfl⟩ := b
    cases e : σ w <;> simp [U.repr_slot,e]
  rw [U.repr_out σ b,U.repr_out σ b]

theorem repr_live (σ : W → Bool) (x : V) : U.Live σ (U.repr σ x) := by
  by_cases b : U.Inside x
  · obtain ⟨w,i,rfl⟩ := b
    rw [U.repr_slot]
    split
    · exact (U.live_slot _ _ _).mpr (fun _ => Or.inl rfl)
    next n => exact (U.live_slot _ _ _).mpr (fun h => (n h).elim)
  rw [U.repr_out σ b]
  exact fun w i e _ => (b ⟨w,i,e⟩).elim

theorem repr_zero (H : ℤ) {σ : W → Bool} {x : V} (b : U.repr σ x = x) :
    U.bias H σ x = 0 := by
  by_cases m : U.Inside x
  · obtain ⟨w,i,rfl⟩ := m
    by_cases h : σ w = true
    · rw [U.repr_slot,if_pos h] at b
      rw [← b]
      simp [bias,U.owner_slot,h,Reserve.endAt,Reserve.first]
    simp [bias,U.owner_slot,h]
  simp [bias,U.owner_out m]

theorem repr_agree {σ τ : W → Bool} {x : V} (b : U.Held σ x ↔ U.Held τ x) :
    U.repr σ x = U.repr τ x := by
  by_cases m : U.Inside x
  · obtain ⟨w,i,rfl⟩ := m
    simp only [U.held_slot] at b
    rw [U.repr_slot,U.repr_slot]
    simp only [b]
  rw [U.repr_out σ m,U.repr_out τ m]

#print axioms repr_zero
end Windows

end Cut.MixWeight
