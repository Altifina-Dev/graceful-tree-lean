import Cut.PickMenuProduct
import Cut.PickStep

/-!
Initial survival for the row process follows from disjoint sets of
menu indices and the single-object availability probabilities.
-/

namespace Cut.Pick

open Finset
noncomputable section

variable {V R : Type*} [DecidableEq V]

open Table

theorem alive_prod (S : Finset V) (x : Table.State V R) :
    alive S x = ∏ v ∈ S, if v ∈ x.1 then (1:ℝ) else 0 := by
  by_cases h : S ⊆ x.1
  · rw [alive,if_pos h]
    exact (prod_eq_one (fun v hv => if_pos (h hv))).symm
  have hn := h
  obtain ⟨v,hv,hv'⟩ := not_subset.mp h
  rw [alive,if_neg hn]
  exact (prod_eq_zero hv (if_neg hv')).symm

variable {I A J : Type*} [DecidableEq I] [Fintype I] (p : I → Law A)

theorem menus_alive (P : Table V R) (t : V → Finset I)
    (ready : (I → A) → Finset V) (q : V → ℝ)
    (dep : ∀ v, ∀ x ∈ (menus p).supp, ∀ y ∈ (menus p).supp,
      (∀ i ∈ t v, x i = y i) → (v ∈ ready x ↔ v ∈ ready y))
    (near : ∀ v w, w ∉ P.near v → Disjoint (t v) (t w))
    (one : ∀ v, (menus p).avg (fun x => if v ∈ ready x then 1 else 0) = q v)
    (S : Finset V) (apart : P.apart S) :
    ((menus p).map (fun x => (ready x,([] : List R)))).avg (alive S) = ∏ v ∈ S, q v := by
  let f (v : V) (x : I → A) : ℝ := if v ∈ ready x then 1 else 0
  have h : ∀ v ∈ S, Depends p (t v) (f v) := by
    intro v _ x hx y hy e
    unfold f
    simp only [dep v x hx y hy e]
  have d : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → Disjoint (t v) (t w) :=
    fun v hv w hw ne => near _ _ (fun close => ne (apart v hv w hw close).symm)
  rw [Law.avg_map]
  simp_rw [alive_prod]
  exact (menus_prod p S t f h d).trans (prod_congr rfl fun v _ => one v)

#print axioms menus_alive

end
end Cut.Pick
