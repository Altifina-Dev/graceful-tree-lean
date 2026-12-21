import Cut.MixDiffuseRoom

/-!
The initial measure may have repeated rows. First combine equal
points, then split the support according to the direction of
translation. Each marginal bound persists on either part.
-/

namespace Cut.MixDiffuse
open Finset MixWeight Spread
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V]

def weight (xs : List V) (a : ℝ) (z : V) :=
  (xs.map (fun x => if x = z then a else 0)).sum

theorem positive (xs : List V) {a : ℝ} (h : 0 ≤ a) (z : V) :
    0 ≤ weight xs a z := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    rw [weight,List.map_cons,List.sum_cons]
    exact add_nonneg (by split <;> first | exact h | exact le_rfl) ih

theorem expand (xs : List V) (a : ℝ) {D : Finset V} (incl : ∀ x ∈ xs, x ∈ D)
    (f : V → ℝ) :
    ∑ z ∈ D, weight xs a z * f z = a * (xs.map f).sum := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    have hx := incl x List.mem_cons_self
    specialize ih fun _ h => incl _ (List.mem_cons_of_mem _ h)
    unfold weight at *
    simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib,ite_mul,zero_mul,
      sum_ite_eq,if_pos hx,ih,mul_add]

variable {path : Bool} {K : ℕ} {H : ℤ} {D : Finset (Tuple path)}
    {w : Tuple path → ℝ} {a B : ℝ}

def Light (D : Finset (Tuple path)) (w : Tuple path → ℝ) (a : ℝ) :=
  ∀ i j, required i j → ∀ c, (∑ x ∈ D, if form i j x = c then w x else 0) ≤ a

theorem Light.sub (h : Light D w a) (positive : ∀ z ∈ D, 0 ≤ w z)
    {t : Finset (Tuple path)} (sub : t ⊆ D) : Light t w a := by
  intro i j req c
  apply le_trans _ (h i j req c)
  apply sum_le_sum_of_subset_of_nonneg sub
  intro x hx _
  split
  · exact positive _ hx
  exact le_rfl

def amount (path : Bool) (K : ℕ) : ℝ := ((K+1)^(arity path-1) : ℕ)

def Preserves (D : Finset (Tuple path)) (w : Tuple path → ℝ)
    (H : ℤ) (z : Tuple path → ℝ) :=
  ∀ i j, required i j → ∀ f : ℤ → ℝ,
    (∑ x ∈ box path H, z x * f (form i j x)) = ∑ x ∈ D, w x * f (form i j x)

theorem one_side {up : Bool} (fit : ∀ x ∈ D, Room H K up x)
    (pos : ∀ z ∈ D, 0 ≤ w z) (light : Light D w a) (b : 0 ≤ B)
    (limit : a ≤ B * amount path K) :
    ∃ z, (∀ x, |z x| ≤ 65536*B) ∧ Preserves D w H z := by
  have loads (r) (hr : r ∈ rules path K up) : Load D w r a := by
    obtain ⟨i,j,h,rfl⟩ := mem_rules.mp hr
    exact light i j h
  have size (r) (hr : r ∈ rules path K up) : a ≤ B * r.shifts.card := by
    obtain ⟨i,j,_,rfl⟩ := mem_rules.mp hr
    change a ≤ B * (shifts i j K up).card
    rw [shift_count]
    exact limit
  obtain ⟨z,small,same⟩ := correct D _ w _ a B pos loads size (fits fit)
  refine ⟨z,fun x => (small x).trans ?_,fun i j req f =>
    same _ (mem_rules.mpr ⟨i,j,req,rfl⟩) f⟩
  apply mul_le_mul_of_nonneg_right _ b
  have cap := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (short path K up)
  exact (sub_le_self _ zero_le_one).trans (cap.trans (by norm_num))

#print axioms one_side

end
end Cut.MixDiffuse
