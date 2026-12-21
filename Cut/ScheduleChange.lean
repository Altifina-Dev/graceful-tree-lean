import Cut.Prepare

/-!
Variation of the squared width.  A payment contributes at each of
two successive thresholds. Combining it with the position counts
at the right endpoint leaves a discrepancy of at most one payment.
-/

namespace Cut.Opening.Prepare
open List

theorem before_mono {a b : ℕ} (h : a ≤ b) (xs : List ℕ) :
    before a xs ≤ before b xs := by
  induction xs with
  | nil => simp [before]
  | cons i xs ih =>
    unfold before at *
    by_cases hi : i < a
    · simp [hi,lt_of_lt_of_le hi h,ih]
    by_cases hj : i < b
    · simp [hi,hj]; omega
    simp [hi,hj,ih]

theorem capped_increment (t : ℕ) (xs : List ℕ) :
    capped (t+1) xs = capped t xs + before (t+1) xs := by
  induction xs with
  | nil => simp [capped,before]
  | cons i xs ih =>
    unfold capped before at *
    by_cases h : i < t+1 <;> simp [h,cap] <;> omega

theorem measured_increment {px py : List ℕ} {es : List Edge}
    (hd : (es.map Edge.payment).Nodup) (t : ℕ) :
    let a : ℤ := before (2*(t+1)) (es.map Edge.payment)
    let b : ℤ := before (t+1) px + before (t+1) py
    let d := measured px py es (t+1) - measured px py es t
    2*(a-b) ≤ d ∧ d ≤ 2*(a-b)+1 := by
  dsimp only [measured]
  rw [show 2*(t+1) = 2*t+1+1 by omega, capped_increment (2*t+1),
    capped_increment (2*t), capped_increment t, capped_increment t]
  have h := (before_range hd (Nat.le_succ (2*t+1))).1
  have g := before_mono (Nat.le_succ (2*t+1)) (es.map Edge.payment)
  simp only [Nat.succ_eq_add_one] at h g
  omega

namespace Schedule

def height (W : ℕ → ℤ) (t : ℕ) := Nat.sqrt (W t).toNat

theorem floor {W : ℕ → ℤ} {t : ℕ} (h : 0 ≤ W t) :
    (height W t : ℤ)*height W t ≤ W t ∧
    W t < (height W t+1 : ℤ)*(height W t+1) := by
  have hn := Nat.sqrt_le (W t).toNat
  have hx := Nat.lt_succ_sqrt (W t).toNat
  rw [← Int.toNat_of_nonneg h]
  unfold height
  exact_mod_cast And.intro hn hx

end Schedule
end Cut.Opening.Prepare
