import Cut.FiberOrbit
import Cut.FiberContract
import Cut.FiberLayer

/-! Each exceptional residue class serves one sign, one scale and
one of the three columns. There are 78 such assignments. -/
namespace Cut.Fibers
open Tiles

def width (i : Fin 13) : ℤ :=
  match i.val with
  | 0 => 5
  | 1 => 9
  | 2 => 15
  | 3 => 21
  | 4 => 35
  | 5 => 63
  | 6 => 105
  | 7 => 147
  | 8 => 245
  | 9 => 441
  | 10 => 735
  | 11 => 1029
  | _ => 1715

theorem all_widths (i : Fin 13) : Width (width i) := by
  revert i
  unfold Width
  decide

theorem enumerate {w : ℤ} (hw : Width w) : ∃ i, width i = w := by
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
  · exact ⟨7,rfl⟩
  · exact ⟨8,rfl⟩
  · exact ⟨9,rfl⟩
  · exact ⟨10,rfl⟩
  · exact ⟨11,rfl⟩
  · exact ⟨12,rfl⟩

structure Style where
  role : Fin 3
  level : Fin 13
  flip : Bool

def Style.code (p : Style) : ℤ :=
  6*(p.level.val:ℤ)+2*(p.role.val:ℤ)+(if p.flip then 1 else 0)

def Style.w (p : Style) := width p.level

theorem Style.scales (p : Style) : Width p.w := all_widths p.level

theorem Style.index (p : Style) : Index p.code := by
  unfold Index Style.code
  split <;> omega

theorem Style.inj {p q : Style} (h : p.code = q.code) : p = q := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨d,e,f⟩
  have level : b = e := by
    by_contra hn
    cases c <;> cases f <;> simp only [code,Bool.false_eq_true,if_false,if_true] at h <;>
      omega
  subst e
  cases c <;> cases f <;> simp [code] at h ⊢ <;> omega

def Assigned (s : ℤ) (p : Style) := Horiz p.code s ∨ Vert p.code s

theorem specific {s : ℤ} {p q : Style} (a : Assigned s p) (b : Assigned s q) : p = q := by
  apply Style.inj
  rcases a with a | a <;> rcases b with b | b
  · exact uniqueH s a b
  · exact (disjoint s p.index a b).elim
  · exact (disjoint s q.index b a).elim
  · exact uniqueV s a b

theorem plan : ∃ f : ℤ → Style, ∀ s p, Assigned s p → f s = p := by
  apply Classical.axiomOfChoice (r := fun s q => ∀ p : Style, Assigned s p → q = p)
  intro s
  by_cases h : ∃ p, Assigned s p
  · obtain ⟨p,hp⟩ := h
    exact ⟨p,fun _ hq => specific hp hq⟩
  · exact ⟨⟨0,0,false⟩,fun p hp => (h ⟨p,hp⟩).elim⟩

def scale (i : Fin 3) : ℤ := if i = 2 then -2 else 1

theorem mode (i : Fin 3) : Mode (scale i) := by
  unfold scale Mode
  split <;> simp

def Shift (s : ℤ) (i : Fin 3) := scale i * s
def Slot (s : ℤ) := 0 ≤ s ∧ s < R
def Fits (s : ℤ) (i : Fin 3) (x : ℤ) := x%R = Shift s i % R

theorem shift_bound {s : ℤ} (hs : Slot s) (i : Fin 3) : |Shift s i| ≤ 2*R := by
  unfold Slot at hs
  unfold Shift scale
  rw [abs_eq_max_neg]
  split <;> omega

theorem shift_sum (s : ℤ) : Shift s 0 + Shift s 1 + Shift s 2 = 0 := by
  change 1*s+1*s+ -2*s=0
  omega

theorem unique_slot {s t x : ℤ} {i : Fin 3} (hs : Slot s) (ht : Slot t)
    (a : Fits s i x) (b : Fits t i x) : s = t := by
  have same : scale i*s ≡ scale i*t [ZMOD R] := a.symm.trans b
  have e : s ≡ t [ZMOD R] := by
    rcases mode i with c|c
    · simpa only [c,one_mul] using same
    · rw [c] at same
      have inv : ((R-1)/2)*(-2) ≡ 1 [ZMOD R] := by decide
      have u := same.mul_left ((R-1)/2)
      rw [← mul_assoc,← mul_assoc] at u
      simpa only [one_mul] using ((inv.symm.mul_right s).trans u).trans (inv.mul_right t)
  exact (Int.emod_eq_of_lt hs.1 hs.2).symm.trans (e.eq.trans (Int.emod_eq_of_lt ht.1 ht.2))

theorem any_slot (i : Fin 3) (x : ℤ) : ∃ s, Slot s ∧ Fits s i x := by
  by_cases h : i = 2
  · refine ⟨((R-1)/2*x)%R,?_,?_⟩
    · unfold Slot R P Q
      omega
    · simp only [Fits,Shift,scale,h,if_true]
      unfold R P Q
      omega
  · refine ⟨x%R,?_,?_⟩
    · unfold Slot R P Q
      omega
    · simp [Fits,Shift,scale,h]

theorem clear_slot {s x : ℤ} {i : Fin 3} (h : Fits s i x) : Clear x ↔ Clear s := by
  have e : Clear x ↔ Clear (Shift s i) := by
    have r : x%P=Shift s i % P ∧ x%Q=Shift s i % Q := by
      unfold Fits R P Q at *
      omega
    unfold Clear
    rw [r.1,r.2]
  rw [e]
  unfold Shift scale
  split
  · exact stable s
  · rw [one_mul]

theorem taken {s : ℤ} {p : Style} (h : Assigned s p) : ¬ Clear s := by
  intro free
  rcases h with a | a
  · exact free.1 (seedH p.index a)
  · exact free.2 (seedV p.index a)

end Cut.Fibers

#print axioms Cut.Fibers.plan
#print axioms Cut.Fibers.any_slot
