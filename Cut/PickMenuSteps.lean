import Cut.PickMenuProduct

/-!
Expose one menu at a time. On either branch the remaining samples
have exactly the same laws. Compare branches by drawing them together.
-/

namespace Cut.Pick

open Finset
noncomputable section

variable {I A J : Type*} [DecidableEq I] [Fintype I] (p : I → Law A)

omit [Fintype I] in
def expose (l : List I) (i : ℕ) (x : I → A) : Law (I → A) :=
  if h : i < l.length then (p l[i]).map (fun a => Function.update x l[i] a)
  else Law.point x

def remaining (f : J → (I → A) → ℝ) (l : List I) (i : ℕ) (x : I → A) (j : J) :=
  (draw p (l.drop i) x).avg (f j)

variable (s : Finset J) (f : J → (I → A) → ℝ) {C : ℝ} (l : List I)

theorem expose_keep (i : ℕ) (hi : i < l.length)
    (x : I → A) (hx : x ∈ (menus p).supp) (y : I → A)
    (hy : y ∈ (expose p l i x).supp) : y ∈ (menus p).supp := by
  rw [expose,dif_pos hi,Law.mem_map] at hy
  obtain ⟨a,ha,rfl⟩ := hy
  exact update_mem p hx ha

omit [Fintype I] in
theorem expose_mean (i : ℕ) (hi : i < l.length) (x : I → A) (j : J) :
    (expose p l i x).avg (fun y => remaining p f l (i+1) y j) =
      remaining p f l i x j := by
  unfold remaining
  rw [List.drop_eq_getElem_cons hi,draw,Law.avg_bind,expose,dif_pos hi,Law.avg_map]

theorem expose_jump
    (bd : ∀ i, ∀ x ∈ (menus p).supp, ∀ y ∈ (menus p).supp,
      (∀ k, k ≠ i → x k = y k) → ∀ j ∈ s, |f j x - f j y| ≤ C)
    (i : ℕ) (hi : i < l.length)
    (x : I → A) (hx : x ∈ (menus p).supp) (y : I → A)
    (hy : y ∈ (expose p l i x).supp) (j : J) (hj : j ∈ s) :
    |remaining p f l (i+1) y j - remaining p f l i x j| ≤ C := by
  rw [expose,dif_pos hi,Law.mem_map] at hy
  obtain ⟨a,ha,rfl⟩ := hy
  unfold remaining
  rw [List.drop_eq_getElem_cons hi,draw,Law.avg_bind,abs_sub_comm]
  apply Law.abs_avg_sub_le
  intro b hb
  exact draw_osc p _ (fun k => k ≠ l[i]) (f j)
    (fun u hu v hv e => bd _ u hu v hv e j hj)
    _ (update_mem p hx hb) _ (update_mem p hx ha) (fun k hk => by
      rw [Function.update_of_ne hk,Function.update_of_ne hk])

#print axioms expose_jump

end
end Cut.Pick
