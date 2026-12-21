import Cut.MixSelectScreen

/-!
Each deleted row is charged to a pair. The total price is at
most the number of ordered neighboring pairs times the largest
pair load. The same bound works for every score simultaneously.
-/

namespace Cut.MixSelect.Rows
open MixMenu Pick Finset
open scoped Classical
noncomputable section

variable {V R I A : Type*} [DecidableEq V] [Fintype V] (P : Rows V R) (p : Menu V I A)

def invalid := P.rows.filter (fun e => ¬P.clear p e)

theorem lost {η : ℝ} {d : ℕ} (test : Bounded d p.test) (h : P.Light η) (pos : 0 ≤ η) :
    ∑ e ∈ P.invalid p, P.w e ≤ Fintype.card V * ((d:ℝ)*d+1)*η := by
  let U (x : V) := (p.near x).erase x
  let pay (e : R) (x y : V) := if x ∈ P.row e then
    (if y ∈ P.row e then P.w e else 0) else 0
  calc
    _ ≤ ∑ e ∈ P.rows, ∑ x : V, ∑ y ∈ U x, pay e x y := by
      unfold invalid
      rw [sum_filter]
      apply sum_le_sum
      intro e he
      have non (x y : V) : 0 ≤ pay e x y := by
        unfold pay
        split_ifs <;> first | exact P.pos e he | exact le_rfl
      have ok (x : V) (_ : x ∈ univ) : 0 ≤ ∑ y ∈ U x, pay e x y :=
        sum_nonneg (fun y _ => non x y)
      split
      · next bad =>
          unfold clear at bad
          push Not at bad
          obtain ⟨x,hx,y,hy,m,ne⟩ := bad
          have a := single_le_sum ok (mem_univ x)
          have b := single_le_sum (s := U x) (f := pay e x)
            (fun z _ => non x z) (mem_erase.mpr ⟨ne,m⟩)
          simpa [pay,hx,hy] using b.trans a
      exact sum_nonneg ok
    _ ≤ ∑ _x : V, ((d:ℝ)*d+1)*η := by
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      rw [sum_comm]
      refine le_trans (b := ∑ _ ∈ U x, η) (sum_le_sum ?_) ?_
      · intro y hy
        have load := h x y (mem_erase.mp hy).1
        unfold pair through at load
        rw [sum_filter,sum_filter] at load
        exact load
      rw [sum_const,nsmul_eq_mul]
      have size := (card_le_card (erase_subset x (p.near x))).trans (p.radius test x)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) pos
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,mul_assoc]

theorem cost {η B : ℝ} {d : ℕ} (test : Bounded d p.test) (h : P.Light η)
    (pos : 0 ≤ η) (nn : 0 ≤ B) {a : R → ℝ} (bound : ∀ e ∈ P.rows, |a e| ≤ B) :
    |(P.screen p).total a - P.total a| ≤ Fintype.card V*((d:ℝ)*d+1)*η*B := by
  have eq : (P.screen p).total a + ∑ e ∈ P.invalid p, P.w e * a e = P.total a :=
    sum_filter_add_sum_filter_not P.rows (P.clear p) _
  rw [abs_sub_comm,← eq,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (P.lost p test h pos) nn))
  rw [sum_mul]
  apply sum_le_sum
  intro e he
  have m := (mem_filter.mp he).1
  rw [abs_mul,abs_of_nonneg (P.pos e m)]
  exact mul_le_mul_of_nonneg_left (bound e m) (P.pos e m)

#print axioms lost
#print axioms cost

end
end Cut.MixSelect.Rows
