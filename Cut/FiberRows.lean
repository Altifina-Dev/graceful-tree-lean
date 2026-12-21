import Cut.FiberStyle

/-! A complete matching on the central part of a residue class. -/
namespace Cut.Fibers
open Tiles

def digit (i : Fin 3) : Fin 7 := ⟨i.val,by omega⟩
def lift (s : ℤ) (i : Fin 3) (q : Row) : Row :=
  let v := turn (digit i) q
  ⟨R*v.x+s, R*v.y+s, R*v.z+ -2*s⟩

theorem lift_read (s : ℤ) (i j : Fin 3) (q : Row) :
    col j (lift s i q) = R*col j (turn (digit i) q) + Shift s j := by
  rcases col_cases j with rfl | rfl | rfl
  · change R*_+s=R*_+1*s
    rw [one_mul]
    rfl
  · change R*_+s=R*_+1*s
    rw [one_mul]
    rfl
  · rfl

theorem lift_role (s : ℤ) (i : Fin 3) (q : Row) :
    col i (lift s i q) = R*q.x + Shift s i := by
  rw [lift_read]
  rcases col_cases i with rfl | rfl | rfl <;> rfl

theorem lift_sum {q : Row} (s : ℤ) (i : Fin 3) (hq : q.Balanced) :
    (lift s i q).Balanced := by
  have bal : (turn (digit i) q).Balanced := by
    unfold Row.Balanced at *
    unfold turn
    split
    · dsimp; omega
    split
    · dsimp; omega
    · exact hq
  unfold Row.Balanced at bal ⊢
  dsimp only [lift]
  unfold R P Q
  omega

variable {m w d s : ℤ} {y z : ℤ → ℤ}

def triple (y z : ℤ → ℤ) (u : ℤ) : Row := ⟨u,y u,z u⟩
def band (d : ℤ) := Set.Icc (-d) d

theorem views (i j : Fin 3) (g : Macro.Template d y z) :
    Set.BijOn (fun u => col j (turn (digit i) (triple y z u))) (band d) (band d) := by
  obtain ⟨k,hk⟩ := turn_col (digit i) j
  simp only [hk]
  rcases col_cases k with rfl | rfl | rfl
  · exact Set.bijOn_id _
  · exact g.yBij
  · exact g.zBij

noncomputable def rows (s d : ℤ) (i : Fin 3) (y z : ℤ → ℤ) :=
  (Finset.Icc (-d) d).toList.map (fun u => lift s i (triple y z u))

theorem mem_rows {a : Row} {i : Fin 3} :
    a ∈ rows s d i y z ↔ ∃ u ∈ band d, lift s i (triple y z u) = a := by
  simp [rows,band,Set.mem_Icc]

theorem unique (s : ℤ) (i : Fin 3) (g : Macro.Template d y z) :
    Distinct (rows s d i y z) := by
  intro j
  unfold rows
  rw [List.map_map]
  apply (Finset.Icc (-d) d).nodup_toList.map_on
  intro u hu v hv e
  have hu' : u ∈ band d := Finset.mem_Icc.mp (Finset.mem_toList.mp hu)
  have hv' : v ∈ band d := Finset.mem_Icc.mp (Finset.mem_toList.mp hv)
  apply (views i j g).injOn hu' hv'
  simp only [Function.comp_apply,lift_read] at e
  exact mul_left_cancel₀ (show R ≠ 0 by decide) (add_right_cancel e)

theorem location (i : Fin 3) (big : Large m) (hw : Width w) (hs : Slot s)
    (g : Macro.Template (rad m w) y z) (a : Row) (ha : a ∈ rows s (rad m w) i y z) :
    a.Balanced ∧ ∀ j, |col j a| ≤ m ∧ Fits s j (col j a) := by
  obtain ⟨u,hu,rfl⟩ := mem_rows.mp ha
  refine ⟨lift_sum _ _ (g.sum _ hu),fun j => ?_⟩
  rw [lift_read]
  have h := (views i j g).mapsTo hu
  refine ⟨(inside big hw (shift_bound hs j)).1 (abs_le.mpr h),?_⟩
  unfold Fits R P Q
  omega

theorem indices {s x : ℤ} {i : Fin 3} (h : Fits s i x) : ∃ u, R*u + Shift s i = x := by
  refine ⟨x/R-(Shift s i)/R,?_⟩
  unfold Fits R P Q at *
  omega

theorem full (i : Fin 3) (big : Large m) (hw : Width w) (hs : Slot s)
    (g : Macro.Template (rad m w) y z) {j : Fin 3} {x : ℤ} (h : Fits s j x)
    (hx : |x| ≤ m-3434*R) : x ∈ (rows s (rad m w) i y z).map (col j) := by
  obtain ⟨u,rfl⟩ := indices h
  have hu := abs_le.mp ((inside big hw (shift_bound hs j)).2 hx)
  obtain ⟨v,hv,e⟩ := (views i j g).surjOn hu
  refine List.mem_map.mpr ⟨_,mem_rows.mpr ⟨v,hv,rfl⟩,?_⟩
  dsimp only at e
  rw [lift_read,e]

end Cut.Fibers

#print axioms Cut.Fibers.full
