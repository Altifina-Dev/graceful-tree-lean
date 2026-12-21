import Cut.PickChoose
import Cut.PickMenuAgree
import Mathlib.Data.Finset.Sum

/-!
Choose all initial menus together, tracking both prescribed counts
and the conditional means of scores in the future selection.
-/

namespace Cut.Pick.Table

open Finset
open scoped Classical
noncomputable section

variable {V R I O J Z : Type*} [DecidableEq V] [DecidableEq I] [Fintype I]

structure Initial (P : Table V R) (u : I → Law O) (ready : (I → O) → Finset V)
    (indices : V → Finset I) (α : V → ℝ) : Prop where
  localTest : ∀ v, ∀ x ∈ (menus u).supp, ∀ y ∈ (menus u).supp,
    (∀ i ∈ indices v, x i = y i) → (v ∈ ready x ↔ v ∈ ready y)
  near : ∀ v w, w ∉ P.near v → Disjoint (indices v) (indices w)
  chance : ∀ v, (menus u).avg (fun x => if v ∈ ready x then 1 else 0) = α v

def Changes (u : I → Law O) (ys : Finset Z) (Y : Z → (I → O) → ℝ) (A : ℝ) :=
  ∀ i, ∀ x ∈ (menus u).supp, ∀ y ∈ (menus u).supp,
    (∀ k, k ≠ i → x k = y k) → ∀ j ∈ ys, |Y j x-Y j y| ≤ A

def firstLaw (R : Type*) (u : I → Law O) (ready : (I → O) → Finset V) :=
  (menus u).map (fun x => (ready x,([] : List R)))

def menuJump (b d : ℕ) (C A : ℝ) := max (amplification b C * (A*d)) A

variable {P : Table V R} {A C η ε U B H : ℝ} {b d m stop k : ℕ}
    {p : ℕ → Law (Option R)} {q : ℕ → V → ℝ} {r : ℕ → R → ℝ}
    {u : I → Law O} {ready : (I → O) → Finset V} {indices : V → Finset I}
    {js : Finset J} {a : J → R → ℝ} {ys : Finset Z} {Y : Z → (I → O) → ℝ}

theorem Plan.setup (t : P.Plan q r p m stop C)
    (sp : P.Sparse b d η) (time : stop ≤ m) (init : P.Initial u ready indices (q 0))
    (cost : ∀ j ∈ js, P.Test (a j) A) (obs : Changes u ys Y A)
    (hH : 1 ≤ H) (len : (Fintype.card I:ℝ) ≤ U*H)
    (num : (js.card:ℝ) + ys.card ≤ B*H^k)
    (u0 : 0 ≤ U) (bb : 0 ≤ B) (eps : 0 < ε)
    (big : concThreshold U (menuJump b d C A) B k ε ≤ H) :
    ∃ x ∈ (menus u).supp, (∀ j ∈ js,
      |P.predict p stop (a j) 0 (ready x,[]) -
        (P.run (firstLaw R u ready) p stop).avg (score (a j))| ≤ ε*H) ∧
      ∀ j ∈ ys, |Y j x-(menus u).avg (Y j)| ≤ ε*H := by
  let f : J ⊕ Z → (I → O) → ℝ := Sum.elim
    (fun j x => P.predict p stop (a j) 0 (ready x,[])) Y
  have bd : Changes u (js.disjSum ys) f (menuJump b d C A) := by
    intro i x hx y hy change s hs
    cases s with
    | inl j =>
      have test := cost j (by simpa using hs)
      exact (menus_smooth u P indices ready init.localTest init.near sp.radius
        i x hx y hy change (t.smooth sp test time 0) (Real.exp_pos _).le test.nonneg).trans
        (le_max_left _ _)
    | inr j =>
      exact (obs i x hx y hy change j (by simpa using hs)).trans (le_max_right _ _)
  obtain ⟨x,hx,est⟩ := menus_linear u (js.disjSum ys) f bd hH len
    (by simpa using num) u0 bb eps big
  refine ⟨x,hx,?_,fun j hj => est (Sum.inr j) (by simp [hj])⟩
  intro j hj
  rw [← start_score,firstLaw,Law.avg_map]
  exact est (Sum.inl j) (by simp [hj])

end
end Cut.Pick.Table
