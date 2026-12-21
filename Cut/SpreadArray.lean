import Cut.SpreadOne

/-! Recover an actual signed array on the required finite domain. -/
namespace Cut.Spread

open Finset
variable {V : Type*} [AddCommGroup V] [DecidableEq V]

def On (ν : Mass V) (D : Finset V) :=
  ∀ R : Finset V, D ⊆ R → ∀ f : V → ℝ, ν f = ∑ x ∈ R, ν (atPoint x) * f x

omit [AddCommGroup V] in
theorem on_mass (D : Finset V) (w : V → ℝ) : On (mass D w) D := by
  intro R h f
  simp only [mass,atPoint,mul_ite,mul_one,mul_zero,sum_ite_eq']
  rw [← sum_subset h]
  · exact sum_congr rfl (fun x hx => by rw [if_pos hx])
  · intro x _ hx
    simp [hx]

theorem on_avg {ν : Mass V} {D : Finset V} (h : On ν D)
    {U D' : Finset V} (fits : ∀ x ∈ D, ∀ u ∈ U, x+u ∈ D') :
    On (avg U ν) D' := by
  intro R hr f
  unfold avg
  simp_rw [div_mul_eq_mul_div]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [h D (by exact fun _ hx => hx)]
  have he (y : V) :
      ν (fun x => atPoint y (x+u)) =
      ∑ x ∈ D, ν (atPoint x) * atPoint y (x+u) :=
    h D (fun _ hx => hx) _
  simp_rw [he,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have hr' := hr (fits x hx u hu)
  simp [atPoint,mul_ite,ite_mul,hr']

def cover (D : Finset V) : List (Rule V) → Finset V
  | [] => D
  | a :: as => cover D as ∪ ((cover D as) ×ˢ a.shifts).image (fun p => p.1 + p.2)

theorem subset_cover (D : Finset V) (as : List (Rule V)) : D ⊆ cover D as := by
  induction as with
  | nil => exact fun _ hx => hx
  | cons a as ih => exact fun _ hx => mem_union_left _ (ih hx)

theorem on_smooth {ν : Mass V} {D : Finset V} (h : On ν D) (as : List (Rule V)) :
    On (smooth ν as) (cover D as) := by
  induction as with
  | nil => intro R _ f; simp [smooth]
  | cons a as ih =>
    have inc : cover D as ⊆ cover D (a::as) := fun _ hx => mem_union_left _ hx
    have fit : ∀ x ∈ cover D as, ∀ u ∈ a.shifts, x+u ∈ cover D (a::as) :=
      fun x hx u hu => mem_union_right _ (mem_image.mpr ⟨(x,u),mem_product.mpr ⟨hx,hu⟩,rfl⟩)
    have hν := on_avg h (fun x hx => fit x (subset_cover D as hx))
    have hw := on_avg ih fit
    intro R hr f
    simp only [smooth,addRule,Pi.sub_apply,Pi.add_apply,sub_mul,add_mul,sum_sub_distrib,
      sum_add_distrib]
    rw [← hν R hr f,← hw R hr f,← ih R (fun _ hx => hr (inc hx)) f]

end Cut.Spread

#print axioms Cut.Spread.on_smooth
