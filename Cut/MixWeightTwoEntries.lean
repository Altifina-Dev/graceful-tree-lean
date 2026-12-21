import Cut.MixWeightPair

/-! Uniform pair estimate for two specified numerical entries. Only
the indices of the two entries need to be prescribed. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Pin
variable {I : Type*} [DecidableEq I]

theorem size (p : Pin I) : p.scope.card ≤ 2 := by
  cases p with
  | single _ _ => simp [scope]
  | gap _ _ _ _ _ => exact (card_insert_le _ _).trans_eq (by simp)

theorem sizes {p q : Pin I} (ne : p.scope ≠ q.scope) :
    2 ≤ (p.scope ∪ q.scope).card ∧ (p.scope ∪ q.scope).card ≤ 4 := by
  refine ⟨?_,(card_union_le _ _).trans (Nat.add_le_add p.size q.size)⟩
  by_contra n
  have sm : (p.scope ∪ q.scope).card ≤ 1 := by omega
  have c := card_pos.mpr p.nonempty
  have d := card_pos.mpr q.nonempty
  have x : p.scope = p.scope ∪ q.scope := eq_of_subset_of_card_le subset_union_left (by omega)
  have y : q.scope = p.scope ∪ q.scope := eq_of_subset_of_card_le subset_union_right (by omega)
  exact ne (x.trans y.symm)

end Pin

theorem Draw.range_le (d : Draw) (r : d.R < d.H) : (d.range.card : ℝ) ≤ 3*(d.H : ℝ) := by
  have h := d.h
  have a : (d.range.card : ℤ) ≤ 3*d.H := by rw [Draw.range,Int.card_Ico]; omega
  exact_mod_cast a

theorem pair_scale {d : Draw} {c : ℝ} (h : 1 ≤ c) (r : d.R < d.H)
    {k : ℕ} (a : 2 ≤ k) (b : k ≤ 4) :
    4*(d.range.card : ℝ)^(k-2)*(c/d.H)^k ≤ 36*c^4/(d.H : ℝ)^2 := by
  have p : 0 < (d.H : ℝ) := by exact_mod_cast d.h
  have g : 0 < c := by linarith
  have e : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  calc
    _ ≤ 4*(3*(d.H : ℝ))^(k-2)*(c/d.H)^k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (d.range_le r) _) (by norm_num)) (by positivity)
    _ = 4*3^(k-2)*c^k/(d.H : ℝ)^2 := by
      rcases e with rfl|rfl|rfl <;> norm_num <;> field_simp <;> ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul _ (pow_le_pow_right₀ h b) (by positivity) (by norm_num)
      rcases e with rfl|rfl|rfl <;> norm_num

namespace Windows
variable {V J C W : Type*} {L : Layout V J C} {path : Bool} (U : Windows L path W)
variable {d : Draw} {D : Reserve path}
variable [Fintype W] [DecidableEq W] (K : Correction d D (Fintype.card W))
variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem pair_uniform (P : Pattern V W path) (nz : P.Good)
    {c : ℝ} (pos : 1 ≤ c) (h : 3/2*(1/(d.H : ℝ)) ≤ c/d.H)
    (a : ∀ x, 3/(Fintype.card W : ℝ)*D.mark x ≤ c/d.H)
    (r : 1/span d.R ≤ c/d.H)
    (p q : Pin (Index V W path)) (dom : P.dom = p.scope ∪ q.scope)
    (ne : p.scope ≠ q.scope) :
    MixMenu.prob (U.proposals K) (fun z => P.active z ∧ p.Holds z.read ∧ q.Holds z.read) ≤
      36*c^4/(d.H : ℝ)^2 := by
  have t := Pin.sizes ne
  rw [← dom,P.dom_size] at t
  exact (U.pair_bound K P nz h a r p q (by rw [dom]; exact subset_union_left)
    (by rw [dom]; exact subset_union_right) ne).trans (pair_scale pos K.short t.1 t.2)

#print axioms pair_uniform
end Windows

end Cut.MixWeight
