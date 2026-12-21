import Cut.MixWeightScreen

/-! Each component gets a list of the surviving proposals and
their original masses. Only the coordinates in that component
are used. There is no renormalization after the internal screen. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

theorem vertex_inj {i : C} {z : Result V W} (s : P.Screen i z) {x y : V}
    (a : x ∈ P.block i) (b : y ∈ P.block i) (m : P.U.Live z.pending x)
    (n : P.U.Live z.pending y) (e : z.label x = z.label y) : x = y := by
  by_contra h
  exact s.1 (x,y) (mem_product.mpr ⟨a,b⟩) ⟨h,m,n,e⟩

theorem edge_inj {i : C} {z : Result V W} (s : P.Screen i z) {x y : Edge V}
    (a : x ∈ P.arcs i) (b : y ∈ P.arcs i) (m : P.U.Paid z.pending x)
    (n : P.U.Paid z.pending y) (e : x.read z.label = y.read z.label) : x = y := by
  by_contra h
  exact s.2 (x,y) (mem_product.mpr ⟨a,b⟩) ⟨h,m,n,e⟩

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def rows (i : C) := P.repaired.supp.filter (P.Screen i)
def weight (i : C) (F : Result V W → Prop) :=
  ∑ z ∈ P.rows i, P.repaired.mass z * MixMenu.hit (F z)

theorem mem_rows {i : C} {z : Result V W} :
    z ∈ P.rows i ↔ z ∈ P.repaired.supp ∧ P.Screen i z := mem_filter

theorem row_nonneg {i : C} {z : Result V W} (h : z ∈ P.rows i) :
    0 ≤ P.repaired.mass z := P.repaired.nonneg _ (P.mem_rows.mp h).1

theorem row_legal {i : C} {z : Result V W} (h : z ∈ P.rows i) :
    P.Legal z := P.repaired_legal (P.mem_rows.mp h).1

theorem weight_eq (i : C) (F : Result V W → Prop) :
    P.weight i F = prob P.repaired (fun z => P.Screen i z ∧ F z) := by
  rw [weight,rows,sum_filter,prob,Pick.Law.avg]
  apply sum_congr rfl
  intro z _
  by_cases h : P.Screen i z <;> simp [h]

theorem weight_le (i : C) (F : Result V W → Prop) :
    P.weight i F ≤ prob P.repaired F := by
  rw [P.weight_eq]
  exact Event.mono _ (fun _ _ h => h.2)

theorem weight_mono (i : C) {F G : Result V W → Prop}
    (m : ∀ z ∈ P.rows i, F z → G z) : P.weight i F ≤ P.weight i G := by
  rw [P.weight_eq,P.weight_eq]
  exact Event.mono _ (fun z hz h => ⟨h.1,m z (P.mem_rows.mpr ⟨hz,h.1⟩) h.2⟩)

theorem weight_lower {c : ℝ} (b : Rate P.d P.D (Fintype.card W) c)
    (i : C) (F : Result V W → Prop) :
    prob P.repaired F ≤ P.weight i F + P.screenCost c i := by
  rw [P.weight_eq]
  apply le_trans _ (add_le_add le_rfl (P.screen_weight b i))
  exact Event.cover _ (fun z _ h => or_iff_not_imp_right.mpr fun k => ⟨not_not.mp k,h⟩)

theorem weight_sum {c : ℝ} (b : Rate P.d P.D (Fintype.card W) c) (i : C) :
    1 - P.screenCost c i ≤ ∑ z ∈ P.rows i, P.repaired.mass z ∧
      ∑ z ∈ P.rows i, P.repaired.mass z ≤ 1 := by
  have t := P.weight_lower b i (fun _ => True)
  have u := P.weight_le i (fun _ => True)
  simp only [weight,prob,MixMenu.hit_true trivial,mul_one,Pick.Law.avg_const] at t u
  exact ⟨sub_le_iff_le_add.mpr t,u⟩

#print axioms weight_sum
end Plan

end Cut.MixWeight
