import Cut.MixWeightWindows

/-! The projected reserve measure has exactly the required marks.
A pending path remembers just the first anchor coordinate. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

open MixRepair

namespace Reserve
variable {path : Bool} (D : Reserve path) {H : ℤ} {b : ℝ}

def anchors := ((D.ordinary ++ D.packet).map Row.a).toFinset

theorem mem_anchors {a : ℤ} :
    a ∈ D.anchors ↔ ∃ u ∈ D.ordinary ++ D.packet, u.a = a := by
  simp only [anchors,List.mem_toFinset,List.mem_map]

theorem mark_nonneg (v : D.Valid H b) (a : ℤ) : 0 ≤ D.mark a := by
  have t (l : List Row) : 0 ≤ (l.map (fun u => hit a u.a)).sum := by
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.map_cons,List.sum_cons]
      exact add_nonneg (by unfold hit; split <;> norm_num) ih
  exact add_nonneg (mul_nonneg (add_nonneg v.pos v.extra) (t _)) (mul_nonneg v.pos (t _))

theorem mark_sum (f : ℤ → ℝ) :
    ∑ a ∈ D.anchors, D.mark a * f a = D.rows (fun u => f u.a) := by
  have one (l : List Row) (m : ∀ u ∈ l, u.a ∈ D.anchors) :
      ∑ a ∈ D.anchors, (l.map (fun u => hit a u.a)).sum * f a =
        (l.map (fun u => f u.a)).sum := by
    induction l with
    | nil => simp
    | cons u l ih =>
      simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib]
      rw [ih (fun x hx => m x (List.mem_cons_of_mem u hx))]
      simp [hit,ite_mul,m u (List.mem_cons_self)]
  simp only [mark,rows,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [one D.ordinary (fun u hu => D.mem_anchors.mpr ⟨u,List.mem_append_left _ hu,rfl⟩),
    one D.packet (fun u hu => D.mem_anchors.mpr ⟨u,List.mem_append_right _ hu,rfl⟩)]

theorem rows_congr {f g : Row → ℝ} (m : ∀ u ∈ D.ordinary ++ D.packet, f u = g u) :
    D.rows f = D.rows g := by
  have a : D.ordinary.map f = D.ordinary.map g :=
    List.map_congr_left (fun u hu => m u (List.mem_append_left _ hu))
  have c : D.packet.map f = D.packet.map g :=
    List.map_congr_left (fun u hu => m u (List.mem_append_right _ hu))
  rw [rows,rows,a,c]

def endAt (H a : ℤ) (i : Pos path) := if i.val = 0 then a else a + MixRepair.gap (H-1)

theorem endAt_eq (v : D.Valid H b) {i : Pos path} (r : retained i)
    {u : Row} (m : u ∈ D.ordinary ++ D.packet) : endAt H u.a i = tuple path u i := by
  rcases r with r|⟨h,r⟩
  · simp [endAt,tuple,r]
  have g := v.gap h u m
  have t : i.val = 3 := by have : arity path = 4 := if_pos h; omega
  simp only [endAt,tuple,t,show ¬(3 : ℕ) = 0 by decide,if_false]
  omega

theorem retained_sum (v : D.Valid H b) {i : Pos path} (r : retained i) (f : ℤ → ℝ) :
    D.rows (fun u => f (endAt H u.a i)) = D.weight H (fun z => f (z i)) := by
  rw [v.position i f]
  exact D.rows_congr (fun _ m => congrArg f (D.endAt_eq v r m))

#print axioms retained_sum
end Reserve

end Cut.MixWeight
