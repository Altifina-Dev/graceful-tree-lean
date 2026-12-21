import Cut.SliceEight

/-!
The weight calculation provides a quota even after any closures
of the permitted sizes. The affine placement and the subsequent
closure realize the quota without changing earlier positions.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh Piles
open scoped Classical

variable {V : Type*} [Fintype V] {R : Rooting V} {w x : V} {A H : Finset V}
    {χ : V → Bool} {S : ℤ} {t : V → ℕ} {n : ℕ}

theorem Path.collect (path : Path R w x χ) (a : Large S) (hg : 0 < groups S)
    (supply : Heavy.Supply (side A χ (χ R.root)) t (groups S).toNat n) :
    ∃ H f G c, Placed S R w x A χ false H f ∧ Closed R H ∧
      Budget R H (3 + 8*(groups S).toNat) ∧ Heavy.Covered S A t n H f G c := by
  let P (j : ℕ) (H : Finset V) (f : V → Slot) :=
    Placed S R w x A χ false H f ∧ Closed R H ∧ Budget R H (3+8*j)
  have size (j H f) (p : P j H f) : H.card ≤ 6+16*j := by
    have := p.2.2.size
    omega
  have first : ∃ H f, P 0 H f := path.start _ _
  suffices q : ∃ H f G c, P (groups S).toNat H f ∧
      Heavy.Covered S (side A χ (χ R.root)) t n H f G c from by
    obtain ⟨H,f,G,c,⟨p,h,b⟩,done⟩ := q
    exact ⟨H,f,G,c,p,h,b,done.widen (filter_subset _ _)⟩
  apply Heavy.collect P supply first size (fun _ _ _ p => p.1.labels)
  intro j J f p hj e choose
  let B := univ.image e
  have card : B.card = 8 := by
    rw [show B = univ.image e from rfl,card_image_of_injective _ e.injective,
      card_univ,Heavy.card_index]
  have sub : B ⊆ side A χ (χ R.root) \ J :=
    image_subset_iff.mpr (fun i _ => mem_sdiff.mpr (choose i))
  have s := size j J f p
  obtain ⟨d,g,hd,eg,ok⟩ := p.1.eight a path p.2.1 hg (by omega) e choose
  obtain ⟨F,steps,old⟩ := close_batch p.2.1 (subset_union_left (s₂ := B)) (card_union_le J B)
  have zone (v) (hv : v ∈ B) : accepts S false (g v) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact .inl ⟨d,hd,i,eg i⟩
  have room := (a.closure_count (m := 0) (by have := a.mu_min; omega)).1
  obtain ⟨h,keep,given,placed,bud⟩ := p.1.batch a path.proper sub ok zone steps card.le
    p.2.2 (by omega)
  refine ⟨d,F,h,hd,subset_union_left.trans steps.sub,keep,?_,placed,old,?_⟩
  · intro i
    have mem : e i ∈ B := mem_image_of_mem e (mem_univ i)
    exact ⟨steps.sub (mem_union_right _ mem),(given mem).trans (eg i)⟩
  rw [show 3 + 8*(j+1) = 3 + 8*j + B.card by omega]
  exact bud

#print axioms Path.collect

end Cut.Slice
