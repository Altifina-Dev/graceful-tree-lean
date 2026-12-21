import Cut.SliceLayout
import Cut.SlicePoints

/-!
The choice of exterior parents is read directly from the positions.
All further payments can be charged by their numerical parent labels.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh List Piles
open scoped Classical

variable {V : Type*} [Fintype V] {R : Rooting V} {H A : Finset V} {χ : V → Bool}
    {f : V → Slot} {S P : ℤ} {w x : V} {t : Out H → ℤ}
    {ss : List Slot} {rows : List Leaf} {n : ℕ}

def Holds (S : ℤ) (A H : Finset V) (f : V → Slot) :=
  ∀ z, fixed S z → ∃ v ∈ A, v ∈ H ∧ f v = z

omit [Fintype V] in
theorem Holds.donors (h : Holds S A H f) (i : ℤ) (e : |i| ≤ mu S) (b : Bool) :
    ∃ v ∈ A, v ∈ H ∧ f v = reference S b i := h _ (.inr ⟨i,e,rfl⟩)

theorem injective_of_labels {y : V → ℤ} {l : List ℤ}
    (ok : (univ.toList.map y ++ l).Perm (line n)) : Function.Injective y := by
  have nd : (line n).Nodup := (nodup_range (n := n)).map (fun _ _ h => Int.ofNat_inj.mp h)
  have simple := (nodup_append.mp (ok.symm.nodup nd)).1
  intro i j e
  exact inj_on_of_nodup_map simple
    (mem_toList.mpr (mem_univ i)) (mem_toList.mpr (mem_univ j)) e

theorem Placed.parents (p : Placed S R w x A χ true H f) (s : R.root ∈ A)
    (pl : Plan S ss rows) (fixed : Holds S A H f) (tag : V → V) (P : ℤ)
    (t : Out H → ℤ) {g : Out H → Option Boundary.Task}
    (hit : ∀ v u, g v = some u → v.val ∈ A) :
    Boundary.Parents (fun z => ∃ v ∈ A, value P S f H t v = z)
      P S ss (frame R H χ tag S f g) t := by
  constructor
  · exact ⟨R.root,s,by rw [at_old P S f t p.start.1,p.start.2]; simp [zero,Slot.label]⟩
  · intro y hy
    obtain ⟨v,hv,m,e⟩ := fixed y (.inl ((pl.positions y).mp hy))
    exact ⟨v,hv,by rw [at_old P S f t m,e]⟩
  · intro b i hi
    obtain ⟨v,hv,m,e⟩ := fixed.donors i hi b
    exact ⟨v,hv,by rw [at_old P S f t m,e,reference_label]; ring⟩
  intro v u h
  exact ⟨v.val,hit v u h,at_new _ _ _ _ _⟩

end Cut.Slice
