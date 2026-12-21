import Cut.ManyLow

/-! Consecutive odd blocks, centered at multiples of their width.
The level is the absolute value of the high digit. -/

namespace Cut.Many
open Finset Tiles
noncomputable section

def radius (r b : ℕ) := b*size r+r
def put (r : ℕ) (u x : ℤ) := u*size r + x
def level (r : ℕ) (x : ℤ) := (x.natAbs + r) / size r

variable {r b : ℕ} {u v x y : ℤ}

theorem size_pos (r : ℕ) : 0 < size r := by unfold size; omega

theorem size_radius (r b : ℕ) : size (radius r b) = size b * size r := by
  unfold radius size
  ring

theorem level_le : level r x ≤ b ↔ x ∈ band (radius r b) := by
  rw [level,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (size_pos _),
    Nat.succ_mul,mem_band,abs_le,radius]
  have e : size r = 2*r+1 := rfl
  omega

theorem equal_digits (hx : x ∈ band r) (hy : y ∈ band r)
    (eq : put r u x = put r v y) : u = v ∧ x = y := by
  rw [mem_band,abs_le] at hx hy
  unfold put at eq
  have sm : (size r:ℤ) = 2*r+1 := by unfold size; omega
  have p : (0:ℤ) ≤ size r := by omega
  have e : u = v := by
    rcases lt_trichotomy u v with a|a|a
    · have h := mul_le_mul_of_nonneg_right (show u+1 ≤ v by omega) p
      rw [add_mul,one_mul] at h
      omega
    · exact a
    · have h := mul_le_mul_of_nonneg_right (show v+1 ≤ u by omega) p
      rw [add_mul,one_mul] at h
      omega
  rw [e] at eq
  exact ⟨e,by omega⟩

theorem digits (r : ℕ) (x : ℤ) :
    ∃ u y, |u| = (level r x:ℤ) ∧ y ∈ band r ∧ x = put r u y := by
  let n := level r x
  have lo : n*size r ≤ x.natAbs + r := Nat.div_mul_le_self _ _
  have hi : x.natAbs + r < n*size r + size r := by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul (size_pos _)).mp (Nat.lt_succ_self _)
  have size' : size r = 2*r+1 := rfl
  let y := (x.natAbs:ℤ) - n*size r
  have h : |y| ≤ (r:ℤ) := by
    unfold y
    rw [← Nat.cast_mul,abs_le]
    omega
  by_cases a : 0 ≤ x
  · exact ⟨n,y,abs_of_nonneg (by positivity),mem_band.mpr h,by unfold put y; omega⟩
  exact ⟨-(n:ℤ),-y,by rw [abs_neg,abs_of_nonneg (by positivity)],
    mem_band.mpr (by rw [abs_neg]; exact h),by unfold put y; rw [neg_mul]; omega⟩

theorem put_level (u : ℤ) (hx : x ∈ band r) : level r (put r u x) = u.natAbs := by
  obtain ⟨v,y,eq,hy,g⟩ := digits r (put r u x)
  obtain ⟨rfl,_⟩ := equal_digits hx hy g
  rw [abs_eq_max_neg] at eq
  omega

theorem put_mem (hu : u ∈ band b) (hx : x ∈ band r) : put r u x ∈ band (radius r b) := by
  rw [← level_le,put_level _ hx]
  rw [mem_band,abs_le] at hu
  omega

def combine (r : ℕ) (t a : Row) : Row :=
  ⟨put r t.x a.x,put r t.y a.y,put r t.z a.z⟩

theorem read (r : ℕ) (t a : Row) (i : Fin 3) :
    col i (combine r t a) = put r (col i t) (col i a) := by
  rcases col_cases i with rfl | rfl | rfl <;> rfl

theorem combined {t a : Row} (ht : Valid b t) (ha : Valid r a) :
    Valid (radius r b) (combine r t a) := by
  refine ⟨?_,fun i => (read _ _ _ i).symm ▸ put_mem (ht.2 i) (ha.2 i)⟩
  have e := ht.1
  have f := ha.1
  unfold Row.Balanced at *
  simp only [combine,put]
  linear_combination (size r:ℤ)*e + f

#print axioms combined
#print axioms put_level
end
end Cut.Many
