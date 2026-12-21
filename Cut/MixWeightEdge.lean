import Cut.MixWeightRange

/-! Marginals of the actual placement product. The formulas for
positive mobile lengths count both signs. A contact uses one sign. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

theorem avg_noise {A : Type*} (q : Pick.Law A) {R : ℤ} (r : 0 ≤ R) (f : A → ℤ → ℝ) :
    q.avg (fun x => noise R (f x)) = noise R (fun t => q.avg (fun x => f x t)) := by
  simp only [noise,← offset_avg r]
  rw [avg_exchange q _ (fun x e => (offset r).avg (fun t => f x (t-e)))]
  exact (offset r).avg_congr fun e _ => avg_exchange q _ (fun x t => f x (t-e))

namespace Layout
variable {V J C : Type*} (L : Layout V J C) (d : Draw)
variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem place_one (x : V) (f : ℤ → ℝ) :
    (L.place d).avg (fun z => f (z x)) =
      noise d.R (fun t => ∑ a ∈ ranks d.H,
        Law.mass d.H (d.p.tested (L.role x) true) a * f (a+t)) := by
  simp only [place,shiftedRaw,Pick.Law.avg_bind,Pick.Law.avg_map,L.one_step d _ _ x f]
  rw [avg_exchange (steps d C) (L.raw d)
    (fun e z => mean d.R (fun t => f (z x+t-e (L.comp x))))]
  have ev (z : V → ℤ) :
      (steps d C).avg (fun e => mean d.R (fun t => f (z x+t-e (L.comp x)))) =
        noise d.R (fun t => f (z x+t)) := by
    rw [steps,Pick.menus_single _ (L.comp x) (fun u => mean d.R (fun t => f (z x+t-u))),
      offset_avg]
    simp only [noise,add_sub_assoc]
  simp only [ev]
  rw [avg_noise (L.raw d) d.r (fun z t => f (z x+t))]
  exact congrArg (noise d.R) (funext fun t =>
    expand_rank (L.raw d) (z := fun z => z x) (fun z h => L.raw_rank d h x) (L.raw_label d x) (fun u => f (u+t)))

theorem place_label (x : V) (j : ℤ) :
    (L.place d).avg (fun z => hit j (z x)) =
      shifted d.H d.R (Law.mass d.H (d.p.tested (L.role x) true)) j := by
  rw [L.place_one d x (hit j),signed_shift]

theorem place_mobile {x y : V} (m : L.Admissible (.mobile x y)) {j : ℤ} (hj : 0 < j) :
    (L.place d).avg (fun z => hit j |z y-z x|) =
      recorded d.H d.R (Law.mass d.H (L.law d.p (.mobile x y))) none j := by
  have b (z : V → ℤ) (hz : z ∈ (L.raw d).supp) : |z y-z x| ∈ ranks d.H := by
    have a := L.raw_rank d hz x
    have c := L.raw_rank d hz y
    simp only [mem_ranks,abs_eq_max_neg] at a c ⊢
    omega
  simp only [place,shiftedRaw,Pick.Law.avg_bind,Pick.Law.avg_map,
    L.two_steps d _ _ m.1 m.2.1 (hit j),Pick.Law.avg_const]
  have sg (z : V → ℤ) := abs_sign d.R (z y-z x) j
  simp only [sg]
  rw [avg_noise (L.raw d) d.r (fun z t => hit j |(|z y-z x|)+t|),abs_mobile _ _ _ hj]
  exact congrArg (noise d.R) (funext fun t =>
    expand_rank (L.raw d) (z := fun z => |z y-z x|) b (L.raw_mobile d m) (fun u => hit j |u+t|))

theorem place_edge {e : Edge V} (m : L.Admissible e) {j : ℤ} (hj : 0 < j) :
    (L.place d).avg (fun z => hit j (e.read z)) =
      contribution d.H d.R (L.law d.p e) e.site j := by
  cases e with
  | mobile x y =>
    simp only [contribution,L.isContact,Bool.false_eq_true,if_false]
    exact L.place_mobile d m hj
  | contact x a =>
    simp only [Edge.read,Edge.site,contribution,law,tag,Tag.law,Scheme.tested_contact,if_true]
    rw [L.place_one d x (fun y => hit j (y-a)),signed_contact]

#print axioms place_label
#print axioms place_edge
end Layout

end Cut.MixWeight
