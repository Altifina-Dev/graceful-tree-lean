import Cut.TilesTable
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Ring

/-! The two increasing coordinates use ordinary digits of width h.
Negating the third coordinate gives digits of width 2h, with the
offset parity recovering the original digit pair. -/

namespace Cut.Tiles

theorem col_cases : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

theorem digit_bound {a l u m v : ℤ} (hm : 0 ≤ m) (ha : l ≤ a ∧ a ≤ u)
    (hv : 0 ≤ v ∧ v < m) : l*m ≤ a*m+v ∧ a*m+v < (u+1)*m := by
  have := Int.mul_le_mul_of_nonneg_right ha.1 hm
  have := Int.mul_le_mul_of_nonneg_right ha.2 hm
  rw [add_mul,one_mul]
  omega

theorem digit_sep {a b m v w : ℤ} (hv : 0 ≤ v ∧ v < m) (hw : 0 ≤ w ∧ w < m)
    (e : a*m+v = b*m+w) : a = b ∧ v = w := by
  have hm : 0 ≤ m := by omega
  rcases lt_trichotomy a b with hl | rfl | hg
  · have := Int.mul_le_mul_of_nonneg_right (show a+1 ≤ b by omega) hm
    rw [add_mul,one_mul] at this
    omega
  · omega
  · have := Int.mul_le_mul_of_nonneg_right (show b+1 ≤ a by omega) hm
    rw [add_mul,one_mul] at this
    omega

def tileRow (h r : ℕ) (u : Tile) : Row :=
  ⟨left u.1*h+u.2, right u.1*h+((u.2 : ℤ)+offset r u.1),
    -(half u.1*(2*h)+(2*(u.2 : ℤ)+offset r u.1))⟩

theorem tile_total (h r : ℕ) (u : Tile) : (tileRow h r u).Balanced := by
  have e := (pair_bounds u.1).2.2.2.1
  simp only [Row.Balanced,tileRow]
  rw [show left u.1 = 2*half u.1 - right u.1 by omega]
  ring

variable {h r : ℕ} {u w : Tile}

theorem third_bounds (hr : 0 < r) (hu : u ∈ tiles h r) :
    -8*(h : ℤ) ≤ (tileRow h r u).z ∧ (tileRow h r u).z < 8*(h : ℤ) := by
  obtain ⟨hv,he⟩ := mem_tiles.mp hu
  obtain ⟨_,_,lo,_,exc⟩ := pair_bounds u.1
  have hm : 0 ≤ 2*(h : ℤ) := by omega
  have hw : 0 ≤ 2*(u.2 : ℤ)+offset r u.1 ∧ 2*(u.2 : ℤ)+offset r u.1 < 2*(h : ℤ) := by
    omega
  have hb := digit_bound hm lo hw
  simp only [tileRow]
  by_cases eq : half u.1 = -4
  · have hz : 0 < 2*(u.2 : ℤ)+offset r u.1 := by
      unfold offset
      cases hbit : bit u.1
      · have := exc eq hbit
        simp
        omega
      · simp
        omega
    rw [eq]
    omega
  · have := digit_bound hm (show -3 ≤ half u.1 ∧ half u.1 ≤ 3 by omega) hw
    omega

theorem tile_bounds (hr : 0 < r) (hu : u ∈ tiles h r) (c : Fin 3) :
    -8*(h : ℤ) ≤ col c (tileRow h r u) ∧ col c (tileRow h r u) < 8*(h : ℤ) := by
  have hv := (mem_tiles.mp hu).1
  have hm : 0 ≤ (h : ℤ) := by omega
  obtain ⟨a,b,_⟩ := pair_bounds u.1
  rcases col_cases c with rfl | rfl | rfl
  · change -8*(h : ℤ) ≤ left u.1*h+u.2 ∧ left u.1*h+u.2 < 8*(h : ℤ)
    exact digit_bound hm a (by omega)
  · change -8*(h : ℤ) ≤ right u.1*h+((u.2 : ℤ)+offset r u.1) ∧
      right u.1*h+((u.2 : ℤ)+offset r u.1) < 8*(h : ℤ)
    exact digit_bound hm b (by omega)
  · exact third_bounds hr hu

theorem tile_injective (hr : r % 2 = 1) (c : Fin 3) :
    Set.InjOn (fun u => col c (tileRow h r u)) ↑(tiles h r) := by
  intro u hu w hw e
  have hv := (mem_tiles.mp hu).1
  have ht := (mem_tiles.mp hw).1
  rcases col_cases c with rfl | rfl | rfl
  · change left u.1*h+u.2 = left w.1*h+w.2 at e
    obtain ⟨a,b⟩ := digit_sep (by omega) (by omega) e
    exact Prod.ext (left_sep _ _ a) (by omega)
  · change right u.1*h+((u.2 : ℤ)+offset r u.1) =
      right w.1*h+((w.2 : ℤ)+offset r w.1) at e
    obtain ⟨a,b⟩ := digit_sep (by omega) (by omega) e
    have d := right_sep _ _ a
    rw [d] at b
    exact Prod.ext d (by omega)
  · change -(half u.1*(2*h)+(2*(u.2 : ℤ)+offset r u.1)) =
      -(half w.1*(2*h)+(2*(w.2 : ℤ)+offset r w.1)) at e
    obtain ⟨a,b⟩ := digit_sep (by omega) (by omega) (neg_inj.mp e)
    have bit_eq : bit u.1 = bit w.1 := by
      unfold offset at b
      cases p : bit u.1 <;> cases q : bit w.1 <;> first | rfl | (simp [p,q] at b; omega)
    have d := half_sep _ _ a bit_eq
    rw [d] at b
    exact Prod.ext d (by omega)

#print axioms tile_total
#print axioms tile_bounds
#print axioms tile_injective

end Cut.Tiles
