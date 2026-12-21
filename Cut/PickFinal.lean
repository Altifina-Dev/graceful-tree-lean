import Cut.PickScale

/-!
Simultaneous selection with local tests. For any requested error
per unit of size, the pair threshold and minimum size are uniform
over all finite tables and choices of menus.
-/

namespace Cut.Pick.Table

open Finset
open scoped Classical
noncomputable section

universe v r i o j z

variable {V : Type v} {R : Type r} {I : Type i} {O : Type o} {J : Type j} {Z : Type z}
    [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype I]

variable {P : Table V R} {A ε η : ℝ} {b d n k : ℕ} {u : I → Law O}
    {ready : (I → O) → Finset V} {indices : V → Finset I} {α : V → ℝ}
    {js : Finset J} {a : J → R → ℝ} {ys : Finset Z} {Y : Z → (I → O) → ℝ}

omit [Fintype V] in
theorem Initial.unit (init : P.Initial u ready indices α) : Pick.unit α := by
  intro x
  rw [← init.chance]
  constructor
  · exact Law.avg_nonneg _ (by intro a _; split <;> norm_num)
  exact Law.avg_le _ (by intro a _; split <;> norm_num)

theorem Scale.choose (s : Scale b d k n A ε η) (pos : 0 < ε)
    (sp : P.Sparse b d η) (init : P.Initial u ready indices α)
    (fit : ∀ x, P.demand x ≤ α x)
    (cost : ∀ j ∈ js, P.Test (a j) A) (obs : Changes u ys Y A)
    (objects : Fintype.card V ≤ n) (count : Fintype.card I ≤ n)
    (num : js.card + ys.card ≤ n^k) :
    ∃ x ∈ (menus u).supp, ∃ y, P.Legal (ready x) y ∧
      (∀ j ∈ js, |score (a j) y - P.total (a j)| ≤ 5*ε*n) ∧
      ∀ j ∈ ys, |Y j x-(menus u).avg (Y j)| ≤ ε*n := by
  have cap := sp.weight_le_card.trans (show (Fintype.card V:ℝ) ≤ n by exact_mod_cast objects)
  have pc : 0 ≤ s.C := by rw [s.eq,capRate]; positivity
  have pay := (mul_le_mul_of_nonneg_left cap pc).trans s.budget
  rw [s.eq,capRate] at pay
  obtain ⟨q,r,p,t,init'⟩ := plan_trim sp init.unit fit s.t0 s.t1 s.pos pay s.cut.le
  change (P.trim α s.τ).Plan q r p (s.L*s.M) s.stop (capRate s.τ b) at t
  rw [← s.eq] at t
  have first : (P.trim α s.τ).Initial u ready indices (q 0) := by
    rw [init']
    exact ⟨init.localTest,init.near,init.chance⟩
  have charges (j : J) (hj : j ∈ js) : (P.trim α s.τ).Test (a j) A :=
    ⟨(cost j hj).bound,(cost j hj).nonneg⟩
  have spend : (Fintype.card I:ℝ) ≤ s.U*n :=
    (Nat.cast_le.mpr count).trans s.len
  have num' : (js.card:ℝ)+ys.card ≤ 1*(n:ℝ)^k := by rw [one_mul]; exact_mod_cast num
  obtain ⟨x,hx,y,legal,actual,final⟩ := t.rounding (sp.trim α s.τ) s.time first
    charges obs s.wide (Nat.pos_of_mul_pos_left s.pos) s.d0 s.d1 s.tiny s.t0.le s.cut
    (weight_nonneg _) ((P.trim_weight α _).trans cap) s.rate s.tail s.size
    spend s.steps num' s.u0 zero_le_one pos s.big s.big'
  refine ⟨x,hx,y,legal,?_,final⟩
  intro j hj
  have a1 := trim_total fit s.t0 (cost j hj)
  have cut : (Fintype.card V:ℝ)*A*s.τ ≤ ε*n := by
    rw [show (Fintype.card V:ℝ)*A*s.τ = s.τ*A*Fintype.card V by ring]
    exact mul_le_mul s.tail (Nat.cast_le.mpr objects) (by positivity) pos.le
  rw [abs_sub_comm] at a1
  apply (abs_sub_le _ ((P.trim α s.τ).total (a j)) _).trans
  exact (add_le_add (actual j hj) (a1.trans cut)).trans_eq (by ring)

theorem selection (b d k : ℕ) (A ε : ℝ) (ha : 0 ≤ A) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ {V : Type v} {R : Type r} {I : Type i} {O : Type o} {J : Type j} {Z : Type z}
      [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype I]
      (P : Table V R) (u : I → Law O) (ready : (I → O) → Finset V)
      (indices : V → Finset I) (α : V → ℝ)
      (js : Finset J) (a : J → R → ℝ) (ys : Finset Z) (Y : Z → (I → O) → ℝ),
    P.Sparse b d η → P.Initial u ready indices α →
    (∀ x, P.demand x ≤ α x) →
    (∀ j ∈ js, P.Test (a j) A) → Changes u ys Y A →
    Fintype.card V ≤ n → Fintype.card I ≤ n → js.card + ys.card ≤ n^k →
    ∃ x ∈ (menus u).supp, ∃ y, P.Legal (ready x) y ∧
      (∀ j ∈ js, |score (a j) y - P.total (a j)| ≤ ε*n) ∧
      ∀ j ∈ ys, |Y j x-(menus u).avg (Y j)| ≤ ε*n := by
  obtain ⟨η,hη,n₀,h⟩ := scales b d k A (ε/5) ha (by positivity)
  refine ⟨η,hη,n₀,?_⟩
  intro n hn V R I O J Z _ _ _ _ P u ready indices α js a ys Y sp init fit costs obs ob nm num
  obtain ⟨s⟩ := h n hn
  obtain ⟨x,hx,y,legal,rows,menus⟩ := s.choose (by positivity) sp init fit costs obs ob nm num
  exact ⟨x,hx,y,legal,fun j hj => (rows j hj).trans_eq (by ring),
    fun j hj => (menus j hj).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))⟩

#print axioms selection

end
end Cut.Pick.Table
