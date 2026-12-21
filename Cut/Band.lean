import Cut.Fibers
import Mathlib.Tactic.Linarith

/-! A finite sequence of matching widths.
For each missing entry outside the central port range choose one width.
Every pair sufficiently close to the ideal split then lies inside a
band of that width. The partners in its old rows shrink uniformly.
-/
namespace Cut.Fibers

def Width (w : ℤ) := w = 5 ∨ w = 9 ∨ w = 15 ∨ w = 21 ∨ w = 35 ∨ w = 63 ∨ w = 105 ∨
    w = 147 ∨ w = 245 ∨ w = 441 ∨ w = 735 ∨ w = 1029 ∨ w = 1715

theorem factors {w : ℤ} (hw : Width w) :
    ∃ (q : ℤ) (k : ℕ), (q = 3 ∨ q = 5 ∨ q = 9 ∨ q = 15) ∧ w = q*7^k := by
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5,0,by decide⟩
  · exact ⟨9,0,by decide⟩
  · exact ⟨15,0,by decide⟩
  · exact ⟨3,1,by decide⟩
  · exact ⟨5,1,by decide⟩
  · exact ⟨9,1,by decide⟩
  · exact ⟨15,1,by decide⟩
  · exact ⟨3,2,by decide⟩
  · exact ⟨5,2,by decide⟩
  · exact ⟨9,2,by decide⟩
  · exact ⟨15,2,by decide⟩
  · exact ⟨3,3,by decide⟩
  · exact ⟨5,3,by decide⟩

theorem bounds {w : ℤ} (hw : Width w) : 5 ≤ w ∧ w ≤ 1715 := by
  unfold Width at hw
  omega

def Good (m t w : ℤ) := 31*m ≤ 10*w*t ∧ 10*w*t ≤ 57*m

theorem choose {m t : ℤ} (lo : m < 500*t) (hi : t ≤ m) :
    ∃ w, Width w ∧ Good m t w := by
  by_cases h5 : 31*m ≤ 10*5*t
  · exact ⟨5,by unfold Width; decide,by unfold Good; omega⟩
  by_cases h9 : 31*m ≤ 10*9*t
  · exact ⟨9,by unfold Width; decide,by unfold Good; omega⟩
  by_cases h15 : 31*m ≤ 10*15*t
  · exact ⟨15,by unfold Width; decide,by unfold Good; omega⟩
  by_cases h21 : 31*m ≤ 10*21*t
  · exact ⟨21,by unfold Width; decide,by unfold Good; omega⟩
  by_cases h35 : 31*m ≤ 10*35*t
  · exact ⟨35,by unfold Width; decide,by unfold Good; omega⟩
  by_cases h63 : 31*m ≤ 10*63*t
  · exact ⟨63,by unfold Width; decide,by unfold Good; omega⟩
  by_cases h105 : 31*m ≤ 10*105*t
  · exact ⟨105,by unfold Width; decide,by unfold Good; omega⟩
  by_cases h147 : 31*m ≤ 10*147*t
  · exact ⟨147,by unfold Width; decide,by unfold Good; omega⟩
  by_cases h245 : 31*m ≤ 10*245*t
  · exact ⟨245,by unfold Width; decide,by unfold Good; omega⟩
  by_cases h441 : 31*m ≤ 10*441*t
  · exact ⟨441,by unfold Width; decide,by unfold Good; omega⟩
  by_cases h735 : 31*m ≤ 10*735*t
  · exact ⟨735,by unfold Width; decide,by unfold Good; omega⟩
  by_cases h1029 : 31*m ≤ 10*1029*t
  · exact ⟨1029,by unfold Width; decide,by unfold Good; omega⟩
  exact ⟨1715,by unfold Width; decide,by unfold Good; omega⟩

def size (m w : ℤ) := (m/R-2)/w-1

theorem size_bounds {m w : ℤ} (hw : Width w) :
    R*w*(size m w+1) + 2*R ≤ m ∧ m ≤ R*w*(size m w+2) + 2*R := by
  obtain ⟨hw1,_⟩ := bounds hw
  have pos : 0 < w := by omega
  have l := Int.emod_add_mul_ediv (m/R-2) w
  have lu := Int.emod_nonneg (m/R-2) pos.ne'
  have r := Int.emod_lt_of_pos (m/R-2) pos
  have z := Int.emod_add_mul_ediv m R
  have h := Int.emod_nonneg m (show R ≠ 0 by decide)
  have f := Int.emod_lt_of_pos m (show 0 < R by decide)
  unfold size
  rw [sub_add_cancel,show (m/R-2)/w-1+2 = (m/R-2)/w+1 by omega,
    mul_assoc R w, mul_assoc R w]
  rw [mul_add,mul_one]
  unfold R P Q at *
  omega

end Cut.Fibers

#print axioms Cut.Fibers.choose
