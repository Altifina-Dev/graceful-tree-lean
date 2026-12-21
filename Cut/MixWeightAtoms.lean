import Cut.MixWeightMaps

/-! Point masses bound the loss when a rounding moves a cumulative
threshold by one unit. -/

noncomputable section
namespace Cut.MixWeight
open Finset

variable {H k c : ℤ} {f g : ℤ → ℤ}

private theorem few (h : 0 < H)
    (b : ((samples H).filter (fun n => f n = k)).card ≤ 24) :
    atom H f k ≤ 8/(H : ℝ) := by
  let s := (samples H).filter (fun n => f n = k)
  have p : 0 < (H : ℝ) := by exact_mod_cast h
  have v := sum_le_card_nsmul s (weight H) (1/(3*(H : ℝ)))
    (fun n hn => (weight_bounds h (mem_filter.mp hn).1).2)
  rw [nsmul_eq_mul] at v
  apply v.trans
  have count : (s.card : ℝ) ≤ 24 := by exact_mod_cast b
  apply (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ 1/(3*(H : ℝ)))).trans
  exact le_of_eq (by ring)

theorem Trade.rank_atom (A : Trade) (i : Bool) (h : 0 < H) (k : ℤ) :
    atom H (A.rank H i) k ≤ 8/(H : ℝ) := by
  apply few h
  let d := match A, i with
    | .u, false | .bar, false => (6 : ℤ)
    | .u, true | .bar, true => 12
    | .v, false => 8
    | .v, true => 24
  let m := if A = .bar then H-1-k else k
  have sub : (samples H).filter (fun n => A.rank H i n = k) ⊆ Ico (d*m) (d*m+24) := by
    intro n hn
    have := (mem_filter.mp hn).2
    rw [mem_Ico]
    cases A <;> cases i <;> simp [rank,d,m] at this ⊢ <;> omega
  apply (card_le_card sub).trans
  rw [Int.card_Ico]
  omega

theorem fold_atom (d : Trade.Code c) (h : 0 < H) (k : ℤ) :
    atom H (fold H c) k ≤ 8/(H : ℝ) := by
  apply few h
  let a := c*(H-k-1)
  let b := c*(H+k)
  have sub : (samples H).filter (fun n => fold H c n = k) ⊆ Ico a (a+c) ∪ Ico b (b+c) := by
    intro n hn
    have := (mem_filter.mp hn).2
    rw [mem_union,mem_Ico,mem_Ico]
    unfold a b
    rcases d with rfl|rfl|rfl|rfl <;> simp only [fold,abs_eq_max_neg] at this <;> omega
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [Int.card_Ico,Int.card_Ico]
  unfold Trade.Code at d
  omega

theorem atom_nonneg (h : 0 < H) : 0 ≤ atom H f k :=
  sum_nonneg (fun _ m => (weight_bounds h (mem_filter.mp m).1).1)

private theorem cdf_bound (h : 0 < H) (k : ℤ)
    (close : ∀ n, |f n-g n| ≤ 1) :
    below H f k ≤ below H g k + atom H g k ∧
    below H g k ≤ below H f k + atom H g (k-1) := by
  unfold below atom
  simp only [sum_filter,← sum_add_distrib]
  constructor <;> apply sum_le_sum <;> intro n m <;>
    have pos := (weight_bounds h m).1
  · have := abs_le.mp (close n)
    split_ifs <;> first | omega | linarith
  · have := abs_le.mp (close n)
    split_ifs <;> first | omega | linarith

theorem cdf_error (d : Trade.Code c) (h : 0 < H) (k : ℤ)
    (close : ∀ n, |f n-fold H c n| ≤ 1) :
    |below H f k - below H (fold H c) k| ≤ 8/(H : ℝ) := by
  obtain ⟨x,y⟩ := cdf_bound h k close
  have a := fold_atom d h k
  have b := fold_atom d h (k-1)
  rw [abs_le]
  constructor <;> linarith

#print axioms Trade.rank_atom
#print axioms cdf_error

end Cut.MixWeight
