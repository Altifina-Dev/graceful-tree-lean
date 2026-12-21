import Cut.MixDiffuseMass

namespace Cut.MixDiffuse
open Finset MixWeight Spread
open scoped Classical
noncomputable section

variable {path : Bool} {K : ℕ} {H : ℤ} {D : Finset (Tuple path)}
    {w : Tuple path → ℝ} {a B : ℝ}

theorem two_sides (fit : ∀ x ∈ D, Room H K true x ∨ Room H K false x)
    (pos : ∀ z ∈ D, 0 ≤ w z) (light : Light D w a) (b : 0 ≤ B)
    (limit : a ≤ B * amount path K) :
    ∃ z, (∀ x, |z x| ≤ 131072*B) ∧ Preserves D w H z := by
  let t (x : Tuple path) := Room H K true x
  have lp : ∀ x ∈ D.filter t, Room H K true x := fun _ h => (mem_filter.mp h).2
  have rp : ∀ x ∈ D.filter (fun y => ¬ t y), Room H K false x := fun x h =>
    (fit x (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2
  obtain ⟨y,hy,left⟩ := one_side lp (fun _ h => pos _ (mem_filter.mp h).1)
    (light.sub pos (filter_subset _ _)) b limit
  obtain ⟨z,hz,right⟩ := one_side rp (fun _ h => pos _ (mem_filter.mp h).1)
    (light.sub pos (filter_subset _ _)) b limit
  refine ⟨fun x => y x+z x,fun x => (abs_add_le ..).trans ?_,?_⟩
  · exact (add_le_add (hy x) (hz x)).trans_eq (by ring)
  intro i j h f
  simp only [add_mul,sum_add_distrib,left i j h f,right i j h f]
  exact sum_filter_add_sum_filter_not D t _

def Enough (xs : List (Tuple path)) (α a : ℝ) :=
  ∀ i j, required i j → ∀ c : ℤ,
    α * (xs.map (fun x => if form i j x = c then (1:ℝ) else 0)).sum ≤ a

theorem smooth_list (xs : List (Tuple path)) {α : ℝ} (pos : 0 ≤ α)
    (fit : ∀ x ∈ xs, Room H K true x ∨ Room H K false x)
    (light : Enough xs α a) (b : 0 ≤ B) (limit : a ≤ B * amount path K) :
    ∃ z : Tuple path → ℝ, (∀ x, |z x| ≤ 131072*B) ∧
      ∀ i j, required i j → ∀ f : ℤ → ℝ,
      (∑ x ∈ box path H, z x * f (form i j x)) =
        α * (xs.map (fun x => f (form i j x))).sum := by
  have incl (x) (hx : x ∈ xs) : x ∈ xs.toFinset := List.mem_toFinset.mpr hx
  have h : Light xs.toFinset (weight xs α) a := by
    intro i j req c
    have e := expand xs α incl (fun x => if form i j x = c then (1:ℝ) else 0)
    simp only [mul_ite,mul_one,mul_zero] at e
    exact e.trans_le (light i j req c)
  obtain ⟨z,low,val⟩ := two_sides
    (fun x hx => fit x (List.mem_toFinset.mp hx))
    (fun x _ => positive xs pos x) h b limit
  exact ⟨z,low,fun i j req f =>
    (val i j req f).trans (expand xs α incl (fun x => f (form i j x)))⟩

#print axioms smooth_list

end
end Cut.MixDiffuse
