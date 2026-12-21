import Cut.MixWeightRaw

/-! Conditional on the common offsets, add independent offsets to
each updated rank. Common offsets cancel along mobile edges. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Layout
variable {V J C : Type*} (L : Layout V J C) (d : Draw)

def moved (e : C → ℤ) (z t : V → ℤ) (x : V) := z x + t x - e (L.comp x)

variable [Fintype V] [DecidableEq V]

def steps (V : Type*) [Fintype V] [DecidableEq V] :=
  Pick.menus (fun _ : V => offset d.r)

theorem one_step (e : C → ℤ) (z : V → ℤ) (x : V) (f : ℤ → ℝ) :
    (steps d V).avg (fun t => f (L.moved e z t x)) =
      mean d.R (fun t => f (z x+t-e (L.comp x))) := by
  unfold steps moved
  rw [Pick.menus_single _ x (fun t => f (z x+t-e (L.comp x))),offset_avg]

theorem two_steps (e : C → ℤ) (z : V → ℤ) {x y : V} (n : x ≠ y)
    (k : L.comp x = L.comp y) (f : ℤ → ℝ) :
    (steps d V).avg (fun t => f |L.moved e z t y-L.moved e z t x|) =
      noise d.R (fun u => f |z y-z x+u|) := by
  simp only [steps,moved,k,shared]
  rw [read_pair _ n (fun a b => f |z y-z x+(b-a)|)]
  simp only [offset_avg,noise]

theorem step_test (e : C → ℤ) (z : V → ℤ) (s : Finset V) (f : V → ℤ → ℝ) :
    (steps d V).avg (fun t => ∏ x ∈ s, f x (L.moved e z t x)) =
      ∏ x ∈ s, mean d.R (fun t => f x (z x+t-e (L.comp x))) := by
  have eq := read_set (fun _ : V => offset d.r) s id (fun _ _ _ _ h => h)
    (fun x t => f x (z x+t-e (L.comp x)))
  simpa only [id_eq,offset_avg] using eq

theorem step_bound (e : C → ℤ) (z : V → ℤ) (s : Finset V) (y : V → ℤ) :
    (steps d V).avg (fun t => ∏ x ∈ s, hit (y x) (L.moved e z t x)) ≤
      (1/span d.R)^s.card := by
  rw [L.step_test d e z s (fun x => hit (y x)),← prod_const]
  exact prod_le_prod
    (fun x _ => (conditional_bounds d.r (e (L.comp x)) (z x) (y x)).1)
    (fun x _ => (conditional_bounds d.r (e (L.comp x)) (z x) (y x)).2)

variable [Fintype J] [DecidableEq J]

def shiftedRaw (e : C → ℤ) : Pick.Law (V → ℤ) :=
  (L.raw d).bind fun z => (steps d V).map (L.moved e z)

theorem shifted_bound (e : C → ℤ) (s : Finset V) (y : V → ℤ) :
    (L.shiftedRaw d e).avg (fun t => ∏ x ∈ s, hit (y x) (t x)) ≤
      (1/span d.R)^s.card := by
  simp only [shiftedRaw,Pick.Law.avg_bind,Pick.Law.avg_map]
  exact (L.raw d).avg_le (fun z _ => L.step_bound d e z s y)

variable [Fintype C] [DecidableEq C]

def place := (steps d C).bind (L.shiftedRaw d)

theorem place_bound (s : Finset V) (y : V → ℤ) :
    (L.place d).avg (fun t => ∏ x ∈ s, hit (y x) (t x)) ≤
      (1/span d.R)^s.card := by
  rw [place,Pick.Law.avg_bind]
  exact (steps d C).avg_le (fun e _ => L.shifted_bound d e s y)

#print axioms place_bound
end Layout

end Cut.MixWeight
