import Cut.PickHit

/-!
Expose the successive proposals. At each stage use the conditional
average of the final score. The bound on a single change depends on
row size and rate, independently of the size of the table.
-/

namespace Cut.Pick.Table

open Finset
open scoped Classical
noncomputable section

variable {V R : Type*} [DecidableEq V] (P : Table V R)

def future (p : ℕ → Law (Option R)) (stop : ℕ) (a : R → ℝ) :
    ℕ → State V R → ℝ
  | 0 => score a
  | i+1 => fun s => (P.step (p (stop-(i+1))) s).avg (future p stop a i)

def predict (p : ℕ → Law (Option R)) (stop : ℕ) (a : R → ℝ) (i : ℕ) :=
  P.future p stop a (stop-i)

variable {P} {a : R → ℝ} {C A η : ℝ} {b d m stop : ℕ}
    {p : ℕ → Law (Option R)} {q : ℕ → V → ℝ} {r : ℕ → R → ℝ}

@[simp] theorem final_score : P.predict p stop a stop = score a := by
  rw [predict,Nat.sub_self,future]

theorem harmonic {i : ℕ} (hi : i < stop) (s : State V R) :
    (P.step (p i) s).avg (P.predict p stop a (i+1)) = P.predict p stop a i s := by
  unfold predict
  rw [show stop-i = stop-(i+1)+1 by omega,future,show stop-(stop-(i+1)+1) = i by omega]

theorem start_score (s : Law (State V R)) :
    s.avg (P.predict p stop a 0) = (P.run s p stop).avg (score a) := by
  have invariant (i : ℕ) (hi : i ≤ stop) :
      s.avg (P.predict p stop a 0) = (P.run s p i).avg (P.predict p stop a i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [ih (by omega),run,Law.avg_bind]
      exact Law.avg_congr _ fun x _ => (harmonic hi x).symm
  simpa using invariant stop le_rfl

def amplification (b : ℕ) (C : ℝ) := Real.exp ((b+1)*C)

theorem Plan.smooth (t : P.Plan q r p m stop C) (sp : P.Sparse b d η)
    (test : P.Test a A) (time : stop ≤ m) (i : ℕ) :
    Smooth (P.predict p stop a i) a A (amplification b C) := by
  let k := ((b : ℝ)+1)*C/m
  have act (j : ℕ) (hj : j ≤ stop) :
      Smooth (P.future p stop a j) a A (Real.exp (j*k)) := by
    induction j with
    | zero =>
      intro x y U _
      simp only [future,Nat.cast_zero,zero_mul,Real.exp_zero,one_mul,gap]
      exact le_add_of_nonneg_right (mul_nonneg test.nonneg (Nat.cast_nonneg _))
    | succ j ih =>
      have h : stop-(j+1) < stop := by omega
      rw [future,Nat.cast_succ,add_mul,one_mul,Real.exp_add]
      exact (ih (by omega)).step test (Real.exp_pos _).le t.pos (t.draw _ h) (t.rate _ h) sp
  have pos := le_trans zero_le_one t.scale
  have mp : 0 < (m : ℝ) := by exact_mod_cast t.pos
  have bound : ((stop-i : ℕ) : ℝ)*k ≤ (b+1)*C := by
    have low : 0 ≤ k := by unfold k; positivity
    have hj : ((stop-i : ℕ) : ℝ) ≤ m := by exact_mod_cast (Nat.sub_le stop i).trans time
    exact (mul_le_mul_of_nonneg_right hj low).trans_eq (mul_div_cancel₀ _ mp.ne')
  intro x y U agree
  exact (act _ (Nat.sub_le stop i) x y U agree).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr bound) (gap_nonneg a test.nonneg x y U))

end
end Cut.Pick.Table
