import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Absorb a fixed constant and a fourth power of the logarithm into
an arbitrarily small fraction of log N. The inequality log x ≤ x−1
is applied after rescaling its argument by a fixed factor.
-/

namespace Cut.Count

open Real

private theorem log_cost (d C : ℝ) (hd : 0 < d) :
    ∃ L : ℕ, ∀ {N : ℕ}, 2^L ≤ N →
      d*(log C+4*log ((Nat.log 2 N+1:ℕ):ℝ)) ≤ log N := by
  let b := log 2
  have hb : 0 < b := log_pos (by norm_num)
  let A := 8*d/b
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨L,hL⟩ := exists_nat_ge ((d*(log C+4*log A)+b)/(b/2))
  refine ⟨L,?_⟩
  intro N hN
  let z := ((Nat.log 2 N+1:ℕ):ℝ)
  have hz : 0 < z := by unfold z; positivity
  have ln : L ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hN
  have lz : (L:ℝ) ≤ z := by unfold z; exact_mod_cast (show L ≤ Nat.log 2 N + 1 by omega)
  have small := (div_le_iff₀ (by positivity : 0 < b/2)).mp (hL.trans lz)
  have grow := log_le_sub_one_of_pos (div_pos hz ha)
  rw [log_div hz.ne' ha.ne'] at grow
  have eq : 4*d*(z/A) = z*(b/2) := by
    unfold A
    field_simp
    ring
  have npos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have pow : (2:ℝ)^(Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 npos.ne'
  have large := log_le_log (by positivity) pow
  rw [log_pow] at large
  have he : z = (Nat.log 2 N:ℝ)+1 := by simp [z]
  change d*(log C+4*log z) ≤ _
  change (Nat.log 2 N:ℝ)*b ≤ _ at large
  linarith only [small,eq,large,mul_le_mul_of_nonneg_left grow hd.le,hd,congrArg (· * b) he]

theorem width_log (d C : ℕ) (hd : 1 ≤ d) (hc : 1 ≤ C) :
    ∃ L : ℕ, ∀ {N s p : ℕ}, 2^L ≤ N → 1 ≤ s → 1 ≤ p →
      N*s ≤ C*p^2*(Nat.log 2 N+1)^4 →
      (1-1/(d:ℝ))*log ((N:ℝ)*s) ≤ 2*log p := by
  have h : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨L,cost⟩ := log_cost d C h
  refine ⟨L,?_⟩
  intro N s p big hs hp size
  have hn : 0 < N := lt_of_lt_of_le (by positivity) big
  have hc' : 0 < C := hc
  have hs' : 0 < s := hs
  have hp' : 0 < p := hp
  have compare : (N:ℝ)*s ≤ C*(p:ℝ)^2*(((Nat.log 2 N + 1:ℕ):ℝ))^4 := by
    exact_mod_cast size
  have mult := log_le_log (by positivity) compare
  rw [log_mul (by positivity : (C:ℝ)*(p:ℝ)^2 ≠ 0) (by positivity),
    log_mul (by positivity : (C:ℝ) ≠ 0) (by positivity),log_pow,log_pow] at mult
  norm_num only [Nat.cast_ofNat] at mult
  have ns : log N ≤ log ((N:ℝ)*s) :=
    log_le_log (by positivity) (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hs))
  have small := (cost big).trans ns
  have le : log C+4*log ((Nat.log 2 N+1:ℕ):ℝ) ≤ log ((N:ℝ)*s)/d :=
    (le_div_iff₀ h).mpr ((mul_comm _ _).le.trans small)
  rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
  linarith only [mult,le]

#print axioms width_log

end Cut.Count
