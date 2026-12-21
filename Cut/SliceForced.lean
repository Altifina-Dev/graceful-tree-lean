import Cut.SliceWindow
import Cut.SliceTrial

/-!
Extending a partial placement by a forced closure step.
All previously placed vertices retain their positions.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh
open scoped Classical

variable {V : Type*} {R : Rooting V} {H F : Finset V} {x : V}
    {b k : ℕ} {S : ℤ} {f : V → Slot}

theorem Clean.one (p : Clean R H f) (a : Large S)
    (few : (H.card : ℤ) ≤ 10000000*mu S)
    (fresh : x ∉ H) (low : (near R H x).card ≤ 9) (c : Bool) :
    ∃ h, Set.EqOn h f (H : Set V) ∧ Extra S c (h x) ∧ Clean R (insert x H) h := by
  let X := H.image f
  let Y := (near R H x).image f
  let E := (arcs R H).image (edgeCost R f)
  obtain ⟨D,r,w⟩ := extra_window S a c
  have cmp : X.card + Y.card*(E.card*3) + Y.card*Y.card < D.card := by
    have l : X.card ≤ H.card := card_image_le
    have m : E.card ≤ H.card := card_image_le.trans (card_le_card (arcs_sub _ _))
    have n : Y.card ≤ 9 := card_image_le.trans low
    have u := Nat.mul_le_mul_right (E.card*3) n
    have v := Nat.mul_le_mul n n
    have := a.mu_min
    omega
  obtain ⟨t,ht,free,clear,distinct⟩ := trial X Y E D cmp
  let g (_ : V) : Slot := ⟨true,t⟩
  have ok : Allowed R H {x} f g := by
    constructor
    · intro u hu v hv _
      exact (mem_singleton.mp hu).trans (mem_singleton.mp hv).symm
    · intro u _
      exact free
    · intro u hu y hy
      obtain rfl := mem_singleton.mp hu
      exact clear _ (mem_image_of_mem f hy)
    intro u hu y hy v hv z hz e
    obtain rfl := mem_singleton.mp hu
    obtain rfl := mem_singleton.mp hv
    exact ⟨rfl,p.labels (mem_near.mp hy).1 (mem_near.mp hz).1
      (distinct (mem_image_of_mem f hy) (mem_image_of_mem f hz) e)⟩
  have apart : Apart R {x} := by
    intro u hu v hv adj
    exact adj.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)
  obtain ⟨h,old,new,valid⟩ := p.extend apart (disjoint_singleton_right.mpr fresh) ok
  rw [union_singleton] at valid
  refine ⟨h,old,?_,valid⟩
  rw [new (mem_singleton_self x)]
  exact w t ht

theorem Steps.place (p : Steps R b H F) (a : Large S) (c : V → Bool) (bound : b ≤ 8)
    (few : (F.card : ℤ) ≤ 10000000*mu S) (clean : Clean R H f) :
    ∃ h, Set.EqOn h f (H : Set V) ∧ Clean R F h ∧
      ∀ x ∈ F, x ∉ H → Extra S (c x) (h x) := by
  induction p with
  | start => exact ⟨f,fun _ _ => rfl,clean,fun _ hx no => (no hx).elim⟩
  | @next J x path fresh _ hi ih =>
    rw [card_insert_of_notMem fresh] at few
    have le : (J.card : ℤ) ≤ 10000000*mu S := by omega
    obtain ⟨g,old,q,spec⟩ := ih le
    obtain ⟨h,fix,val,good⟩ := q.one a le fresh (by omega) (c x)
    refine ⟨h,fun _ e => (fix (path.sub e)).trans (old e),good,?_⟩
    intro v hv no
    rcases mem_insert.mp hv with rfl|m
    · exact val
    rw [fix m]
    exact spec _ m no

end Cut.Slice
