import Cut.ScaleHighFits

/-!
Trial windows for forced insertions. The thinner window is used
for the color class opposite the root. Multiples of 24 there
separate the future prescribed slots by residue.
-/

namespace Cut.Slice

open ScaleHigh Finset

def Extra (S : ℤ) (sameColor : Bool) (z : Slot) : Prop :=
  z.high = true ∧ z.depth%24 = 0 ∧
  if sameColor then 2800*T S ≤ 1000*z.depth ∧ 1000*z.depth ≤ 2820*T S
  else 78000*T S ≤ 100000*z.depth ∧ 100000*z.depth ≤ 78000*T S + 2*S

theorem Extra.outer {S : ℤ} {b : Bool} {z : Slot} (h : Extra S b z) : Outer S z := by
  refine Or.inr (Or.inr (Or.inr ⟨h.1,?_⟩))
  cases b
  · exact Or.inr h.2.2
  exact Or.inl h.2.2

theorem extra_window (S : ℤ) (a : Large S) (b : Bool) :
    ∃ D : Finset ℤ, 1000000000*mu S ≤ (D.card : ℤ) ∧
      ∀ t ∈ D, Extra S b ⟨true,t⟩ := by
  let l := if b then 2800*T S / 24000 else 78000*T S / 2400000
  let J := Icc (l+1) (l+1000000000*mu S)
  refine ⟨J.image (fun i => 24*i),?_,?_⟩
  · have inj : Function.Injective (fun i : ℤ => 24*i) := by
      intro i j e
      exact mul_left_cancel₀ (by decide : (24 : ℤ) ≠ 0) e
    rw [card_image_of_injective _ inj,Int.card_Icc]
    omega
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have := a.big
  rw [mem_Icc] at hi
  refine ⟨rfl,by simp,?_⟩
  cases b <;> simp [l,mu,radix,T] at hi ⊢ <;> omega

end Cut.Slice
