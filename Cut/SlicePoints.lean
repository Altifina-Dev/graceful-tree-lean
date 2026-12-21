import Cut.SliceColumns
import Cut.EndsClosed

/-!
Converting the two kinds of positions to signed coordinates.
In the closed region the coordinate is determined by the outer
slot. Every vertex outside that region uses the high reference.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh List Restore.Signed
open Boundary (labelAt)
open scoped Classical

variable {V : Type*} {R : Rooting V} {H A : Finset V} {χ : V → Bool}
    {f : V → Slot} {S P : ℤ} {W : ℕ} {w x : V} {t : Out H → ℤ}

def anchor (S : ℤ) (z : Slot) : Anchor :=
  ⟨if z.high then 4*a0 S-2*z.depth else 2*z.depth-4*a0 S,z.high⟩

noncomputable def points (S : ℤ) (f : V → Slot) (H : Finset V) (t : Out H → ℤ) (v : V) :
    Anchor :=
  if h : v ∈ H then anchor S (f v) else ⟨-2*t ⟨v,h⟩,true⟩

noncomputable def value (P S : ℤ) (f : V → Slot) (H : Finset V) (t : Out H → ℤ) : V → ℤ :=
  Compress.old (points S f H t) (4*a0 S) (4*Q0 P S)

theorem at_old (P S : ℤ) (f : V → Slot) (t : Out H → ℤ) {v : V} (hv : v ∈ H) :
    value P S f H t v = 2*(f v).label (2*P) := by
  simp only [value,Compress.old,points,dif_pos hv,anchor,Anchor.label,Slot.label,Q0]
  cases (f v).high <;> simp
  omega

theorem at_new (P S : ℤ) (f : V → Slot) (t : Out H → ℤ) (v : Out H) :
    value P S f H t v.val = labelAt P S t v := by
  simp [value,Compress.old,points,v.property,Anchor.label,labelAt,Q0,b0]
  omega

def InteriorRange (S : ℤ) (W : ℕ) (t : Out H → ℤ) :=
  ∀ v, t v%2 = 0 ∧ 4*ScaleHigh.R S < t v ∧ t v < 2*W

theorem Placed.fit (p : Placed S R w x A χ true H f) (a : Large S)
    (wide : 2*ScaleHigh.R S < 4*W) (r : InteriorRange S W t) (v : V) :
    mag (points S f H t v).x ≤ (8*W : ℕ) ∧ (4 : ℤ) ∣ (points S f H t v).x := by
  unfold points
  split
  next h =>
    obtain ⟨ok,e⟩ := p.outer_even a h
    obtain ⟨l,_,u⟩ := ok.fit a
    have := a.room
    have := a.boundary
    have := a.big
    simp only [mag,Int.natCast_natAbs,anchor,abs_eq_max_neg]
    split <;> omega
  next h =>
    have := r ⟨v,h⟩
    have := a.room
    have := a.big
    simp only [mag,Int.natCast_natAbs,abs_eq_max_neg]
    omega

theorem Placed.plain (p : Placed S R w x A χ true H f) (a : Large S)
    (start : R.root ∈ A) (r : InteriorRange S W t)
    (v : V) (no : v ∉ A) (ne : v ≠ x) :
    (points S f H t v).high = true ∧ (points S f H t v).x ≠ 0 := by
  have large := a.room
  have big := a.big
  have base := a.base
  unfold points
  split
  next h =>
    by_cases hw : v = w
    · rw [hw,p.top.2]
      simp [anchor]
      omega
    have nr : v ≠ R.root := fun e => no (e.symm ▸ start)
    have ex := (p.zone _ h nr hw ne).resolve_right (fun m => no (Piles.side_mem.mp m.1).1)
    have hi := ex.1
    have range := ex.2.2
    refine ⟨hi,?_⟩
    simp only [anchor,hi,↓reduceIte]
    unfold T at range
    split at range <;> omega
  next h =>
    have := r ⟨v,h⟩
    exact ⟨rfl,by dsimp; omega⟩

end Cut.Slice
