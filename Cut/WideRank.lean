import Cut.ScheduleTrace
import Mathlib.Data.Nat.Log

/-!
Cost of an increasing sequence of direct steps. Each dyadic interval
of starting ranks in the middle range costs at most twice the ratio
bound. The first and last ranges use additive bounds on the steps.
-/

namespace Cut.Opening.Prepare.Schedule

namespace Rank

def dyadic (a x : ℕ) := 2*a*Nat.log 2 x + a*x / 2^Nat.log 2 x

theorem dyadic_lt {a x : ℕ} (ha : 0 < a) :
    dyadic a x < 2*a*(Nat.log 2 x+1) := by
  have hh : a*x / 2^Nat.log 2 x < 2*a := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
    rw [pow_succ] at hi
    linarith only [Nat.mul_lt_mul_of_pos_left hi ha]
  rw [dyadic,Nat.mul_succ]
  omega

theorem dyadic_increases {a x y : ℕ} (ha : 0 < a) (hx : 0 < x)
    (lt : x < y) (step : a*x+x ≤ a*y) :
    dyadic a x < dyadic a y := by
  rcases Nat.eq_or_lt_of_le (Nat.log_mono_right (b := 2) lt.le) with h | h
  · have e := Nat.pow_log_le_self 2 hx.ne'
    unfold dyadic
    rw [← h]
    apply Nat.add_lt_add_left
    change a*x / 2^Nat.log 2 x + 1 ≤ _
    rw [Nat.le_div_iff_mul_le (by positivity),Nat.succ_mul]
    have := Nat.div_mul_le_self (a*x) (2^Nat.log 2 x)
    omega
  · exact (dyadic_lt ha).trans_le ((Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _))

def value (h a k T x : ℕ) :=
  if x < 2*(h*h) then x/h else
  if x ≤ T then 2*h + dyadic a x else 3*h + x/k

variable {h a k T F x y : ℕ}

theorem early (hh : 0 < h) (small : x < 2*(h*h)) : x/h < 2*h := by
  rw [Nat.div_lt_iff_lt_mul hh,Nat.mul_assoc]
  exact small

theorem bound (hh : 0 < h) (ha : 0 < a) (hk : 0 < k)
    (budget : 2*a*(Nat.log 2 T+1) ≤ h) (span : F ≤ k*(131*h)) :
    value h a k T F ≤ 3*h+131*h := by
  unfold value
  split
  · have := early hh (by assumption : F < 2*(h*h))
    omega
  split
  · rename_i le
    have := (dyadic_lt (x := F) ha).trans_le
      ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right le) _)).trans budget)
    omega
  · have : F/k ≤ 131*h := (Nat.div_le_div_right span).trans_eq (Nat.mul_div_cancel_left _ hk)
    omega

theorem inc_div {b : ℕ} (hb : 0 < b) (step : x+b ≤ y) : x/b < y/b := by
  change x/b+1 ≤ y/b
  rw [Nat.le_div_iff_mul_le hb,Nat.succ_mul]
  have := Nat.div_mul_le_self x b
  omega

theorem increases (hh : 0 < h) (ha : 0 < a) (hk : 0 < k)
    (budget : 2*a*(Nat.log 2 T+1) ≤ h) (lt : x < y)
    (first : x < 2*(h*h) → x+h ≤ y)
    (middle : 2*(h*h) ≤ x → x ≤ T → a*x+x ≤ a*y)
    (last : T ≤ x → x+k ≤ y) :
    value h a k T x < value h a k T y := by
  have hdiv := Nat.zero_le (y/k)
  by_cases lo : x < 2*(h*h)
  · have := early hh lo
    have := inc_div hh (first lo)
    unfold value
    split_ifs <;> omega
  have h₀ : 0 < h*h := by positivity
  have h₁ : ¬ y < 2*(h*h) := by omega
  simp only [value,if_neg lo,if_neg h₁]
  by_cases hi : x ≤ T
  · have := (dyadic_lt (x := x) ha).trans_le
      ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hi) _)).trans budget)
    have := dyadic_increases ha (by omega) lt (middle (by omega) hi)
    split_ifs <;> omega
  · have := inc_div hk (last (by omega))
    split_ifs <;> omega

#print axioms increases
#print axioms bound

end Rank

end Cut.Opening.Prepare.Schedule
