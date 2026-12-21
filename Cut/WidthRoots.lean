import Cut.WidthBounds
import Cut.ScheduleProfile

/-!
Square-root estimates for the measured widths. In the early range
the linear term starts at the principal root. In the late range the
width is within one scheduling unit of k.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening.Prepare

variable {m K J B E h g N W Q t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    (d : I.Placement W Q)
variable {n R b : ℕ}


structure Conditions (J B h W Q n R : ℕ) : Prop where
  windows : 12582912 ≤ W
  height : 2048*B ≤ h
  bands : 120*n ≤ J
  pos : 1 ≤ n
  budget : 10000000000000*Q*(n*n+Schedule.speed n+1)*J ≤ B
  room : 128*(100000*n*n+2*R) ≤ h

noncomputable abbrev square (s : Bool) :=
  Opening.Prepare.measured (d.used s).x (d.used s).y (d.used s).edges

noncomputable abbrev ht (s : Bool) := Schedule.height (square d s)

theorem early_root {a : ℕ} {Z : ℕ → ℤ} (hb : 0 < B) (hh : 5 ≤ h)
    (lo : 1048576*↑(B*B:ℕ)*↑(h*h:ℕ)+(a:ℤ)*a ≤ 2097152*↑(B*B:ℕ)*Z t)
    (hi : ↑(B*B:ℕ)*Z t ≤ 4*(↑(B*B:ℕ)*↑(h*h:ℕ)+(a:ℤ)*a)) :
    let w := Schedule.height Z t
    0 ≤ Z t ∧ h ≤ 2*w ∧ a ≤ 4096*B*w ∧ B*w ≤ 2*(B*h+a) := by
  let w := Schedule.height Z t
  have pos : 0 ≤ Z t := by
    apply nonneg_of_mul_nonneg_right _ (show (0:ℤ) < 2097152*↑(B*B:ℕ) by positivity)
    exact le_trans (by positivity) lo
  obtain ⟨le,lt⟩ := Schedule.floor pos
  have H : 1048576*(B*B)*(h*h)+a*a < 2097152*(B*B)*((w+1)*(w+1)) := by
    exact_mod_cast lo.trans_lt (mul_lt_mul_of_pos_left lt (by positivity))
  have U : (B*B)*(w*w) ≤ 4*((B*B)*(h*h)+a*a) := by
    exact_mod_cast (mul_le_mul_of_nonneg_left le (by positivity)).trans hi
  have small : h*h < 2*((w+1)*(w+1)) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 1048576*(B*B))
    linarith only [H,Nat.zero_le (a*a)]
  have he : h ≤ 2*w := by
    by_contra! hgt
    have := Nat.mul_self_le_mul_self (show 2*(w+1) ≤ h+1 by omega)
    nlinarith only [this,small,hh]
  refine ⟨pos,he,?_,?_⟩
  · apply Nat.mul_self_le_mul_self_iff.mp
    have hn := Nat.mul_le_mul_left (B*B) (Nat.mul_self_le_mul_self (show w+1 ≤ 2*w by omega))
    linarith only [hn,H,Nat.zero_le ((B*B)*(h*h)),Nat.zero_le ((B*B)*(w*w))]
  · apply Nat.mul_self_le_mul_self_iff.mp
    linarith only [U,Nat.zero_le (B*h*a)]

theorem late_root {k : ℕ} {Z : ℕ → ℤ} (hn : 1 ≤ n) (hk : 16*(n*n) ≤ k)
    (lo : 16*↑(n*n:ℕ)*|Z t - (k:ℤ)*k| ≤ (k:ℤ)*k) :
    let w := Schedule.height Z t
    0 ≤ Z t ∧ k ≤ 2*w ∧ w ≤ 2*k ∧ k ≤ w+Schedule.unit w n ∧ w ≤ k+Schedule.unit w n := by
  let w := Schedule.height Z t
  let A := 16*(n*n)
  have he : 16 ≤ A := Nat.le_mul_of_pos_right _ (Nat.mul_pos hn hn)
  have a : (A:ℤ)*|Z t - (k:ℤ)*k| ≤ (k:ℤ)*k := by simpa [A] using lo
  have h₁ := (mul_le_mul_of_nonneg_left (le_abs_self (Z t-(k:ℤ)*k)) (Int.natCast_nonneg A)).trans a
  have h₂ := (mul_le_mul_of_nonneg_left (neg_le_abs (Z t-(k:ℤ)*k)) (Int.natCast_nonneg A)).trans a
  have pos : 0 ≤ Z t := by
    apply nonneg_of_mul_nonneg_right _ (show (0:ℤ) < A by omega)
    have cmp : (k:ℤ)*k ≤ (A:ℤ)*(k*k:ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_left (k*k) (show 0 < A by omega)
    linarith only [h₂,cmp]
  obtain ⟨le,lt⟩ := Schedule.floor pos
  have H : A*(k*k) ≤ A*((w+1)*(w+1)) + k*k := by
    have : (A:ℤ)*(k*k:ℤ) ≤ A*((w+1:ℤ)*(w+1)) + (k*k:ℤ) := by
      linarith only [h₂,mul_le_mul_of_nonneg_left lt.le (Int.natCast_nonneg A)]
    exact_mod_cast this
  have U : A*(w*w) ≤ A*(k*k)+k*k := by
    have : (A:ℤ)*(w*w:ℤ) ≤ A*(k*k:ℤ)+(k*k:ℤ) := by
      linarith only [h₁,mul_le_mul_of_nonneg_left le (Int.natCast_nonneg A)]
    exact_mod_cast this
  have kp : 0 < k := by omega
  have small : A*k ≤ A*w+2*k := by
    by_cases q : w+1 ≤ k
    · apply Nat.le_of_mul_le_mul_left _ kp
      linarith only [H,Nat.mul_le_mul_left A (Nat.mul_le_mul_right (w+1) q),
        Nat.mul_le_mul_left k (show A ≤ k from hk)]
    · exact (Nat.mul_le_mul_left A (show k ≤ w by omega)).trans (Nat.le_add_right _ _)
  have big : A*w ≤ A*k+k := by
    by_cases q : k ≤ w
    · apply Nat.le_of_mul_le_mul_left _ kp
      linarith only [U,Nat.mul_le_mul_left A (Nat.mul_le_mul_right w q)]
    · exact (Nat.mul_le_mul_left A (show w ≤ k by omega)).trans (Nat.le_add_right _ _)
  have many : k ≤ 2*w := by
    by_contra! e
    have := Nat.mul_le_mul_left A e.le
    linarith only [Nat.mul_le_mul_right k he,this,small,kp]
  have few : w ≤ 2*k := by
    by_contra! e
    have := Nat.mul_le_mul_left A e.le
    linarith only [Nat.mul_le_mul_right k he,this,big,kp]
  refine ⟨pos,many,few,?_,?_⟩
  · rw [← Nat.sub_le_iff_le_add',Schedule.unit,Nat.le_div_iff_mul_le (by positivity),Nat.sub_mul,
      Nat.sub_le_iff_le_add]
    unfold A at small
    linarith only [small,many,Nat.zero_le w]
  · rw [← Nat.sub_le_iff_le_add',Schedule.unit,Nat.le_div_iff_mul_le (by positivity),Nat.sub_mul,
      Nat.sub_le_iff_le_add]
    unfold A at big
    linarith only [big,many,Nat.zero_le w]

#print axioms early_root
#print axioms late_root

end Cut.Join.Grid.Width
