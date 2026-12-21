import Cut.PickMenuAlive
import Cut.PickMenuConc
import Cut.PickCouple

/-!
When a single coordinate changes, every affected object is near
any one of them. The radius bound thus also bounds the initial
difference set for coupled row processes.
-/

namespace Cut.Pick

open Finset
noncomputable section

open Table

variable {V R : Type*}
variable {I A J : Type*} [DecidableEq I] [Fintype I] (p : I → Law A)

variable (P : Table V R) (t : V → Finset I)
    (ready : (I → A) → Finset V) {d : ℕ}
    (dep : ∀ v, ∀ x ∈ (menus p).supp, ∀ y ∈ (menus p).supp,
      (∀ i ∈ t v, x i = y i) → (v ∈ ready x ↔ v ∈ ready y))
    (near : ∀ v w, w ∉ P.near v → Disjoint (t v) (t w))
    (radius : ∀ v, (P.near v).card ≤ d)
    (i : I) (x : I → A) (hx : x ∈ (menus p).supp)
    (y : I → A) (hy : y ∈ (menus p).supp)
    (change : ∀ k, k ≠ i → x k = y k)

include dep near radius hx hy change

theorem menus_agree :
    ∃ U : Finset V, U.card ≤ d ∧ Agree (ready x,([] : List R)) (ready y,[]) U := by
  have stable (w : V) (h : i ∉ t w) : w ∈ ready x ↔ w ∈ ready y :=
    dep w x hx y hy (fun k hk => change k (fun e => h (e ▸ hk)))
  by_cases hit : ∃ v, i ∈ t v
  · obtain ⟨v,hv⟩ := hit
    exact ⟨P.near v,radius v,fun w hw => stable w (disjoint_left.mp (near v w hw) hv)⟩
  exact ⟨∅,by simp,fun w _ => stable w (fun hw => hit ⟨w,hw⟩)⟩

theorem menus_smooth {f : State V R → ℝ} {a : R → ℝ} {B K : ℝ}
    (smooth : Smooth f a B K) (hp : 0 ≤ K) (hb : 0 ≤ B) :
    |f (ready x,[]) - f (ready y,[])| ≤ K * (B*d) := by
  obtain ⟨U,hu,h⟩ := menus_agree p P t ready dep near radius i x hx y hy change
  refine (smooth _ _ _ h).trans (mul_le_mul_of_nonneg_left ?_ hp)
  simpa [gap,score] using mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) hb

#print axioms menus_smooth

end
end Cut.Pick
