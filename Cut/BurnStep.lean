import Cut.BurnWeight

/-!
One contraction. Open the two spare rows, form a balanced row with
the specified terminal and return the other four entries to the
terminal lists. Each list grows by one.
-/

namespace Cut.Burn

open Fibers Tiles List

variable {m x : ℤ} {T U : Columns} {i j k : Fin 3} {a b u : Row}

def rowOf (f : Fin 3 → ℤ) := Row.mk (f 0) (f 1) (f 2)

theorem read_row (c : Fin 3) (f : Fin 3 → ℤ) : col c (rowOf f) = f c := by
  rcases col_cases c with rfl | rfl | rfl <;> rfl

theorem permuted_sum (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (u : Row) :
    u.x+u.y+u.z = col i u + col j u + col k u := by
  rcases col_cases i with rfl | rfl | rfl <;>
    rcases col_cases j with rfl | rfl | rfl <;>
    rcases col_cases k with rfl | rfl | rfl <;>
    first | contradiction | (simp [col] <;> omega)

def replaced (T : Columns) (a b u : Row) (c : Fin 3) :=
  (T c ++ [col c a,col c b]).erase (col c u)

def Change (T U : Columns) (a b u : Row) :=
  ∀ c, (T c ++ [col c a,col c b]).Perm (U c ++ [col c u])

theorem change (hit : x ∈ T i) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (eq : x + col j a + col k b = 0) :
    ∃ (u : Row) (U : Columns), u.Balanced ∧ col i u = x ∧ Change T U a b u := by
  let f := fun c => if c = i then x else if c = j then col c a else col c b
  let u := rowOf f
  have he (c) : col c u = f c := read_row c _
  have hx : col i u = x := by simp [he,f]
  have hu : u.Balanced := by
    rw [Row.Balanced,permuted_sum ij ik jk,hx,he,he]
    simpa [f,ij.symm,ik.symm,jk.symm] using eq
  refine ⟨u,replaced T a b u,hu,hx,?_⟩
  intro c
  have h : col c u ∈ T c ++ [col c a,col c b] := by
    rw [he]
    unfold f
    split
    · rename_i h
      subst c
      exact mem_append_left _ hit
    · apply mem_append_right
      split <;> simp
  exact (perm_cons_erase h).trans (perm_append_comm (l₁ := [col c u]))

noncomputable def rowCost (m : ℤ) (u : Row) := weight m u.x + weight m u.y + weight m u.z

theorem row_high (m : ℤ) (u : Row) (i : Fin 3) :
    weight m (col i u) ≤ rowCost m u := by
  unfold rowCost
  rcases col_cases i with rfl | rfl | rfl <;> simp [col] <;> omega

theorem row_low (hx : |x| ≤ m) (large : m/500 < |x|) (h : Smaller x u) :
    8*rowCost m u ≤ 3*weight m x := by
  have h₀ : 8*weight m u.x ≤ weight m x := smaller_weight hx large (h 0)
  have h₁ : 8*weight m u.y ≤ weight m x := smaller_weight hx large (h 1)
  have h₂ : 8*weight m u.z ≤ weight m x := smaller_weight hx large (h 2)
  unfold rowCost
  omega

namespace Change

variable (h : Change T U a b u)
include h

theorem length (c : Fin 3) : (U c).length = (T c).length+1 := by
  have := (h c).length_eq
  simp only [length_append,length_cons,length_nil] at this
  omega

theorem weight_eq (m : ℤ) :
    cost m U + rowCost m u = cost m T + rowCost m a + rowCost m b := by
  have e (c) := ((h c).map (weight m)).sum_eq
  simp only [map_append,sum_append,map_cons,map_nil,sum_cons,sum_nil] at e
  have h₀ := e 0
  have h₁ := e 1
  have h₂ := e 2
  simp [col] at h₀ h₁ h₂
  unfold cost rowCost
  omega

theorem decreases (hx : |x| ≤ m) (large : m/500 < |x|)
    (sa : Smaller x a) (sb : Smaller x b) (hi : col i u = x) : cost m U < cost m T := by
  have := h.weight_eq m
  have := row_low hx large sa
  have := row_low hx large sb
  have high := row_high m u i
  rw [hi] at high
  have hp : 1 ≤ weight m x := Nat.one_le_pow _ _ (by decide)
  omega

end Change

#print axioms change
#print axioms Change.decreases

end Cut.Burn
