import Cut.MixWeightMiddle

/-! Any two untreated vertices using different seeds are independent
conditional on the component offsets. In particular this applies
across a window boundary and along every interior window edge. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Layout
variable {V J C : Type*} (L : Layout V J C) (d : Draw)
variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

theorem one_untouched (e : C → ℤ) {x : V} (a : L.role x = none) (f : ℤ → ℝ) :
    (L.shiftedRaw d e).avg (fun z => f (z x)) = (d.entry (e (L.comp x))).avg f := by
  simp only [shiftedRaw,Pick.Law.avg_bind,Pick.Law.avg_map,L.one_step d _ _ x f]
  rw [L.raw_label d x (fun u => mean d.R (fun t => f (u+t-e (L.comp x)))),a,d.entry_avg]
  rfl

theorem two_untouched (e : C → ℤ) {x y : V} (ne : L.seed x ≠ L.seed y)
    (a : L.role x = none) (b : L.role y = none) (f : ℤ → ℤ → ℝ) :
    (L.shiftedRaw d e).avg (fun z => f (z x) (z y)) =
      (d.entry (e (L.comp x))).avg (fun u => (d.entry (e (L.comp y))).avg (f u)) := by
  have n : x ≠ y := fun h => ne (congrArg L.seed h)
  let F (u v t r : ℤ) := f (u+t-e (L.comp x)) (v+r-e (L.comp y))
  simp only [shiftedRaw,Pick.Law.avg_bind,Pick.Law.avg_map]
  have step (z : V → ℤ) :
      (steps d V).avg (fun t => f (L.moved e z t x) (L.moved e z t y)) =
        (offset d.r).avg (fun t => (offset d.r).avg (F (z x) (z y) t)) :=
    read_pair (fun _ : V => offset d.r) n (F (z x) (z y))
  simp only [step]
  rw [L.raw_separate d ne a b
    (fun u v => (offset d.r).avg (fun t => (offset d.r).avg (F u v t)))]
  simp only [d.entry_avg,← offset_avg d.r]
  exact (uniform d.h).avg_congr fun u _ =>
    avg_exchange (uniform d.h) (offset d.r) (fun v t => (offset d.r).avg (F u v t))

#print axioms two_untouched
end Layout

end Cut.MixWeight
