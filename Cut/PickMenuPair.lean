import Cut.PickMenuLaw

/-!
Shared future samples preserve agreement on a set of coordinates.
A single exposure affects at most one of two observables depending on
disjoint sets, giving exact factorization.
-/

namespace Cut.Pick

open Finset
noncomputable section

variable {I A J : Type*} [DecidableEq I] [Fintype I] (p : I → Law A)

omit [Fintype I] in
theorem draw_single (i : I) (f : A → ℝ) (l : List I) (x : I → A) :
    (draw p l x).avg (fun y => f (y i)) =
      if i ∈ l then (p i).avg f else f (x i) := by
  induction l generalizing x with
  | nil => simp [draw]
  | cons k l ih =>
    simp only [draw,Law.avg_bind,ih]
    by_cases h : i ∈ l
    · simp [h]
    by_cases e : i = k
    · subst k
      simp [h]
    simp [e,h]

theorem menus_single (i : I) (f : A → ℝ) :
    (menus p).avg (fun y => f (y i)) = (p i).avg f := by
  simp [menus,draw_single]

theorem draw_osc (l : List I) (P : I → Prop) (f : (I → A) → ℝ) {C : ℝ}
    (bd : ∀ x ∈ (menus p).supp, ∀ y ∈ (menus p).supp,
      (∀ i, P i → x i = y i) → |f x - f y| ≤ C)
    (x : I → A) (hx : x ∈ (menus p).supp) (y : I → A) (hy : y ∈ (menus p).supp)
    (eq : ∀ i, P i → x i = y i) :
    |(draw p l x).avg f - (draw p l y).avg f| ≤ C := by
  induction l generalizing x y with
  | nil => simpa [draw] using bd x hx y hy eq
  | cons i l ih =>
    rw [draw,draw,Law.avg_bind,Law.avg_bind,← Law.avg_sub,← sub_zero ((p i).avg _)]
    apply Law.abs_avg_sub_le
    intro a ha
    rw [sub_zero]
    refine ih _ (update_mem p hx ha) _ (update_mem p hy ha) ?_
    intro j hj
    by_cases e : j = i
    · subst j
      simp
    rw [Function.update_of_ne e,Function.update_of_ne e,eq j hj]

theorem draw_fixed (l : List I) {t : Finset I} {f : (I → A) → ℝ}
    (hf : Depends p t f) {i : I} (hi : i ∉ t) {x : I → A} (hx : x ∈ (menus p).supp)
    {a : A} (ha : a ∈ (p i).supp) :
    (draw p l (Function.update x i a)).avg f = (draw p l x).avg f := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply draw_osc p l (fun j => j ∈ t) _ _ _ (update_mem p hx ha) _ hx
  · intro j hj
    exact Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
  intro u hu v hv e
  rw [hf u hu v hv e,sub_self,abs_zero]

omit [DecidableEq I] [Fintype I] in
private theorem factor (q : Law A) (f g : A → ℝ) (c : ℝ)
    (h : ∀ a ∈ q.supp, f a = c) :
    q.avg (fun a => f a * g a) = q.avg f * q.avg g := by
  have e : q.avg f = c := (q.avg_congr h).trans (q.avg_const c)
  rw [e,← q.avg_const_mul]
  exact q.avg_congr fun a ha => by rw [h a ha]

theorem draw_mul (l : List I) {t u : Finset I} {f g : (I → A) → ℝ}
    (hf : Depends p t f) (hg : Depends p u g) (d : Disjoint t u)
    {x : I → A} (hx : x ∈ (menus p).supp) :
    (draw p l x).avg (fun y => f y * g y) = (draw p l x).avg f * (draw p l x).avg g := by
  induction l generalizing x with
  | nil => simp [draw]
  | cons i l ih =>
    simp only [draw,Law.avg_bind]
    refine ((p i).avg_congr (fun a ha => ih (update_mem p hx ha))).trans ?_
    by_cases h : i ∈ t
    · have h' := disjoint_left.mp d h
      rw [mul_comm]
      simp_rw [mul_comm ((draw p l (Function.update x i _)).avg f)]
      exact factor _ _ _ ((draw p l x).avg g) (fun _ ha => draw_fixed p l hg h' hx ha)
    exact factor _ _ _ ((draw p l x).avg f) (fun _ ha => draw_fixed p l hf h hx ha)

theorem menus_mul {t u : Finset I} {f g : (I → A) → ℝ}
    (hf : Depends p t f) (hg : Depends p u g) (d : Disjoint t u) :
    (menus p).avg (fun y => f y * g y) = (menus p).avg f * (menus p).avg g :=
  draw_mul p _ hf hg d (baseline_mem p)

#print axioms menus_mul

end
end Cut.Pick
