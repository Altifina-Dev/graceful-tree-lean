import Cut.FiberRows

/-! A selected row can be opened at the prescribed entry throughout
the whole interval of suitable trial values. -/

namespace Cut.Fibers
open Tiles

def Target (p : Style) (x : ℤ) := if p.flip then x ≥ 0 else x ≤ 0

def Useful (m s : ℤ) (p : Style) (T : List Row) :=
  ∀ x v : ℤ, Target p x → Good m |x| p.w → |x| ≤ m →
    Fits s p.role v → 1000000*|2*v+x| ≤ m →
    ∃ a ∈ T, col p.role a = v ∧ Smaller x a

structure Piece (m s : ℤ) (p : Style) (T : List Row) : Prop where
  distinct : Distinct T
  location : ∀ a ∈ T, a.Balanced ∧ ∀ j, |col j a| ≤ m ∧ Fits s j (col j a)
  full : ∀ j x, Fits s j x → |x| ≤ m-3434*R → x ∈ T.map (col j)
  useful : Useful m s p T

variable {m s : ℤ}

def Response (m : ℤ) (p : Style) (y z : ℤ → ℤ) :=
  ∀ x a b d u : ℤ, Target p x → Good m |x| p.w →
    |a| ≤ 2*R → |b| ≤ 2*R → |d| ≤ 2*R →
    1000000*|2*(R*u+a)+x| ≤ m → |u| ≤ rad m p.w ∧
      100*|R*y u + b| ≤ 99*|x| ∧ 100*|R*z u + d| ≤ 99*|x|

theorem response (big : Large m) (p : Style) :
    ∃ y z, Macro.Template (rad m p.w) y z ∧ Response m p y z := by
  by_cases e : p.flip = true
  · obtain ⟨y,z,g,r⟩ := mirrored big p.scales
    refine ⟨y,z,g,?_⟩
    intro x a b d u sign good ha hb hd hn
    simp [Target,e] at sign
    exact r _ _ _ _ u good ha hb hd (by rwa [abs_of_nonneg sign])
  · obtain ⟨y,z,g,r⟩ := prepared big p.scales
    refine ⟨y,z,g,?_⟩
    intro x a b d u sign good ha hb hd hn
    simp [Target,e] at sign
    exact r _ _ _ _ u good ha hb hd (by rwa [abs_of_nonpos sign,sub_neg_eq_add])

theorem piece (big : Large m) (hs : Slot s) (p : Style) : ∃ T, Piece m s p T := by
  obtain ⟨y,z,g,r⟩ := response big p
  refine ⟨rows s (rad m p.w) p.role y z,unique _ _ g,
    location p.role big p.scales hs g,fun _ _ => full p.role big p.scales hs g,?_⟩
  intro x v sign good _ fit near
  obtain ⟨u,rfl⟩ := indices fit
  have info (j : Fin 3) := r x _ _ _ u sign good (shift_bound hs p.role)
    (shift_bound hs j) (shift_bound hs j) near
  refine ⟨_,mem_rows.mpr ⟨u,abs_le.mp (info 0).1,rfl⟩,lift_role _ _ _,?_⟩
  intro j
  by_cases e : j = p.role
  · subst j
    rw [lift_role]
    change 100*|R*u+Shift s p.role| ≤ _
    have h := (bounds p.scales).2
    have low : 31*m ≤ 10*p.w*|x| := good.1
    have h' := mul_le_mul_of_nonneg_right h (abs_nonneg x)
    rw [mul_assoc] at low
    have hx := abs_le.mp (le_refl |x|)
    rw [abs_eq_max_neg] at near
    rw [abs_eq_max_neg]
    omega
  · rw [lift_read]
    obtain ⟨k,hk⟩ := turn_col (digit p.role) j
    rw [hk]
    rcases col_cases k with rfl | rfl | rfl
    · exfalso
      have q := hk ⟨1,2,3⟩
      generalize p.role = i at e q
      rcases col_cases i with rfl | rfl | rfl <;> rcases col_cases j with rfl | rfl | rfl <;>
        first | exact e rfl | revert q; decide
    · exact (info j).2.1
    · exact (info j).2.2

end Cut.Fibers

#print axioms Cut.Fibers.piece
