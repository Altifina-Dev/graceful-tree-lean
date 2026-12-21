import Cut.MixPlaceSetting

/-!
Numerical demand after omitting the rows that meet discarded
sites or boundary labels. Sum by the owner component, then by
individual vertex, edge or window.
-/

namespace Cut.MixPlace
open MixWeight MixSelect MixRepair Finset
open MixMenu (prob)
open scoped Classical
noncomputable section

variable {V J C W S : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
    [Fintype S] {M B : ℕ} {P : Plan V J C W path}
namespace Setting
variable (s : Setting P S M B)
    [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def demand (a : Asset) := s.sheet.mass (fun e => a ∈ (s.sheet.order e).need)

theorem labels (j : ℤ) :
    s.demand (.label j) ≤ s.scale * (Fintype.card V/(P.d.H:ℝ) -
      Windows.labelLoss P.D j + Fintype.card V * P.increase) := by
  let f (i : C) (z : Result V W) := Asset.label j ∈ need P M s.zero i z
  refine (s.scale_bound f (fun _ _ _ _ h => h)).trans
    (mul_le_mul_of_nonneg_left (le_trans ?_ (P.row_labels j)) s.pos)
  refine P.global_cover univ P.L.comp f (fun x => P.labelEvent x j) ?_
  intro i z _ h
  obtain ⟨x,a,b⟩ := (mem_label P).mp h
  exact ⟨x,mem_univ _,P.mem_block.mp a,b⟩

theorem lengths (j : ℤ) :
    s.demand (.length j) ≤ s.scale * (P.d.upper P.ω - Windows.stepLoss P.D (hit j) -
      (if s.zero then P.D.mark j else 0) + P.s.card*(4*P.increase)) := by
  let f (i : C) (z : Result V W) := Asset.length j ∈ need P M s.zero i z
  refine (s.scale_bound f (fun _ _ _ _ h => h)).trans
    (mul_le_mul_of_nonneg_left (le_trans ?_ (P.row_bills s.zero s.bundled j)) s.pos)
  refine P.global_cover P.s (fun g => P.L.comp g.left) f (fun g => P.billEvent s.zero g j) ?_
  intro i z _ h
  obtain ⟨g,a,b⟩ := (mem_fee P).mp h
  exact ⟨g,(P.mem_arcs.mp a).1,(P.mem_arcs.mp a).2,b⟩

theorem pending (j : ℤ) :
    s.demand (MixMark.head path M j) ≤ P.D.mark j := by
  let f (i : C) (z : Result V W) := MixMark.head path M j ∈ need P M s.zero i z
  refine (s.upper f (fun _ _ _ _ h => h)).trans (le_trans ?_ (P.row_pending j))
  refine P.global_cover univ (fun w => P.L.comp (P.first w)) f (fun w => P.pendingEvent w j) ?_
  intro i z _ h
  obtain ⟨w,a,b⟩ := (mem_anchor P).mp h
  exact ⟨w,mem_univ _,P.mem_windows.mp a,b⟩

#print axioms labels
#print axioms lengths
#print axioms pending

end Setting
end
end Cut.MixPlace
