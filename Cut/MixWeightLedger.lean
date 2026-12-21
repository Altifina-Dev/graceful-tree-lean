import Mathlib.Tactic.LinearCombination
import Cut.MixWeightGain
import Cut.MixWeightBaseline

/-!
Each supply can have a different size. Give a side of mass m
the same intensity m/n at each of its n available vertices.
The net demand follows from the one-vertex identity alone.
-/

noncomputable section
namespace Cut.MixWeight

open Finset

def intensity (m : ℝ) (n : ℕ) := m / n

def Fits (m : ℝ) (n : ℕ) := 0 ≤ m ∧ 0 < n ∧ 8*m ≤ n

theorem Fits.small {m : ℝ} {n : ℕ} (a : Fits m n) :
    0 ≤ intensity m n ∧ 8*intensity m n ≤ 1 := by
  have p : 0 < (n : ℝ) := by exact_mod_cast a.2.1
  unfold intensity
  rw [← mul_div_assoc,div_le_iff₀ p,one_mul]
  exact ⟨div_nonneg a.1 p.le,a.2.2⟩

theorem Fits.total {m : ℝ} {n : ℕ} (a : Fits m n) :
    n*intensity m n = m := by
  have p : 0 < (n : ℝ) := by exact_mod_cast a.2.1
  unfold intensity
  field_simp

namespace Deal

def added (D : Deal) (H k : ℤ) (i : Bool) (r : ℝ) :=
  let d : ℝ := if i then D.second else D.first
  let t := D.trade
  d * (t.eval H i r (fun x y => cut k |H-1-x-y|) - comp H k) +
    if (if i then D.other else D.contact) then
      t.eval H i r (fun _ y => cut k y) - base H (cut k)
    else 0

def chargeAt (D : Deal) (H k : ℤ) (m : ℝ) (n l : ℕ) :=
  n * D.added H k false (intensity m n) + l * D.added H k true (intensity m l)

private theorem linear (D : Deal) (H k : ℤ) (i : Bool) (r : ℝ) :
    D.added H k i r = r * D.added H k i 1 := by
  simp only [added,Trade.mobile,Trade.contact,comp,add_sub_cancel_left]
  split_ifs <;> ring

theorem chargeAt_eq (D : Deal) (H k : ℤ) {m : ℝ} {n l : ℕ}
    (a : Fits m n) (b : Fits m l) :
    D.chargeAt H k m n l = m * D.gain H k := by
  rw [chargeAt,linear _ _ _ false,linear _ _ _ true,← mul_assoc,← mul_assoc,
    a.total,b.total]
  simp only [added,Trade.mobile,Trade.contact,comp,Bool.false_eq_true,↓reduceIte,
    Bool.not_true,Bool.not_false,add_sub_cancel_left,gain,change,contacts]
  cases D.contact <;> cases D.other <;>
    simp only [Bool.false_eq_true,↓reduceIte] <;> ring

theorem label_balance (D : Deal) {H y : ℤ} (hy : y ∈ ranks H) {m : ℝ} {n l : ℕ}
    (a : Fits m n) (b : Fits m l) :
    n * (∑ x ∈ ranks H, D.trade.joint H false (intensity m n) x y) +
    l * (∑ x ∈ ranks H, D.trade.joint H true (intensity m l) x y) =
      ((n : ℝ)+l)/H := by
  rw [Trade.joint_col _ _ _ hy,Trade.joint_col _ _ _ hy,mul_add,mul_add,
    ← mul_assoc,← mul_assoc,a.total,b.total]
  simp only [Bool.not_true,Bool.not_false]
  ring

end Deal

namespace Case

def massI (T : Case) (s : ℕ) := s/T.det * T.e
def massII (T : Case) (s : ℕ) := s/T.det * T.b

def ledger (T : Case) (H k : ℤ) (d t s : ℕ) :=
  d * comp H k + t * base H (cut k) + s * independent H k +
    T.massI s * T.I.gain H k + T.massII s * T.II.gain H k

def error (T : Case) (H : ℤ) (d s : ℕ) : ℝ :=
  (d + (s : ℝ) + T.massI s * T.I.charge + T.massII s * T.II.charge) / H

variable {T : Case} {H k : ℤ}

theorem nonneg (v : T.Valid) (s : ℕ) : 0 ≤ T.massI s ∧ 0 ≤ T.massII s := by
  obtain ⟨x,y⟩ := T.coeff
  have := positive v
  unfold massI massII
  constructor <;> positivity

theorem repair (v : T.Valid) (p : Test H k) (s : ℕ) :
    T.massI s * T.I.ideal H k + T.massII s * T.II.ideal H k = s * F H k := by
  rw [massI,massII,mul_assoc,mul_assoc,← mul_add,T.cancellation p]
  have := positive v
  field_simp

theorem discrepancy (v : T.Valid) (p : Test H k) (d t s : ℕ) :
    |T.ledger H k d t s - (d+t+s : ℕ) * U H k| ≤ T.error H d s := by
  obtain ⟨x,y⟩ := nonneg v s
  have eq : T.ledger H k d t s - (d+t+s : ℕ) * U H k =
      d * (comp H k - U H k) + s * (independent H k - (U H k-F H k)) +
      T.massI s * (T.I.gain H k - T.I.ideal H k) +
      T.massII s * (T.II.gain H k - T.II.ideal H k) := by
    unfold ledger
    rw [uniform_rank p]
    push_cast
    linear_combination repair v p s
  rw [eq]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (le_refl _)).trans
  apply (add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _)).trans
  simp only [abs_mul,abs_of_nonneg x,abs_of_nonneg y,
    abs_of_nonneg (show (0 : ℝ) ≤ d by positivity),
    abs_of_nonneg (show (0 : ℝ) ≤ s by positivity)]
  have l := mul_le_mul_of_nonneg_left (comp_error p) (Nat.cast_nonneg (α := ℝ) d)
  have m := mul_le_mul_of_nonneg_left (independent_error p) (Nat.cast_nonneg (α := ℝ) s)
  have i := mul_le_mul_of_nonneg_left (T.I.gain_error p.1 k) x
  have j := mul_le_mul_of_nonneg_left (T.II.gain_error p.1 k) y
  apply (add_le_add (add_le_add (add_le_add l m) i) j).trans
  exact le_of_eq (by unfold error; ring)

#print axioms Deal.chargeAt_eq
#print axioms Deal.label_balance
#print axioms discrepancy

end Case
end Cut.MixWeight
