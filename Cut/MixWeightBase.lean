import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
Sample the triangular law at the midpoints of 6H equal cells,
with the exact integrated mass of each cell. The thresholds of
all three folded affine maps occur at cell boundaries.
-/

noncomputable section
namespace Cut.MixWeight
open Finset

def ranks (H : ℤ) := Ico 0 H
def samples (H : ℤ) := ranks (6*H)
def weight (H n : ℤ) : ℝ := (12*(H : ℝ)-2*n-1)/(6*(H : ℝ))^2
def triangle (H x : ℤ) : ℝ := (x : ℝ)*(12*H-x)/(6*(H : ℝ))^2

def below (H : ℤ) (f : ℤ → ℤ) (k : ℤ) :=
  ∑ n ∈ samples H with f n < k, weight H n

def atom (H : ℤ) (f : ℤ → ℤ) (k : ℤ) :=
  ∑ n ∈ samples H with f n = k, weight H n

def U (H k : ℤ) : ℝ := k/(H : ℝ)
def F (H k : ℤ) : ℝ := (U H k)^2-U H k
def G (H k : ℤ) : ℝ := (if 2*k ≤ H then 0 else (2*U H k-1)^2) - U H k

variable {H k : ℤ}

theorem mem_ranks {n : ℤ} : n ∈ ranks H ↔ 0 ≤ n ∧ n < H := mem_Ico

theorem mem_samples {n : ℤ} : n ∈ samples H ↔ 0 ≤ n ∧ n < 6*H := mem_Ico

theorem rank_card (h : 0 ≤ H) : ((ranks H).card : ℝ) = H := by
  rw [ranks,Int.card_Ico,sub_zero]
  exact_mod_cast Int.toNat_of_nonneg h

theorem telescope (f : ℤ → ℝ) {a b : ℤ} (le : a ≤ b) :
    ∑ i ∈ Ico a b, (f (i+1) - f i) = f b - f a := by
  obtain ⟨n,e⟩ : ∃ n : ℕ, b = a+n := ⟨(b-a).toNat,by omega⟩
  subst b
  clear le
  induction n with
  | zero => simp
  | succ n ih =>
    have step : Ico a (a+(↑(n+1) : ℤ)) = insert (a+n) (Ico a (a+n)) := by
      ext i
      simp only [mem_insert,mem_Ico]
      omega
    rw [step,sum_insert (by simp),ih,Nat.cast_succ,← add_assoc]
    ring

theorem weight_sum {a b : ℤ} (le : a ≤ b) :
    ∑ n ∈ Ico a b, weight H n = triangle H b - triangle H a := by
  rw [← telescope (triangle H) le]
  apply sum_congr rfl
  intro i _
  unfold weight triangle
  push_cast
  ring

theorem normalized (h : 0 < H) : ∑ n ∈ samples H, weight H n = 1 := by
  rw [samples,ranks,weight_sum (by omega)]
  have p : 0 < (H : ℝ) := by exact_mod_cast h
  unfold triangle
  push_cast
  field_simp
  ring

theorem weight_bounds (h : 0 < H) {n : ℤ} (m : n ∈ samples H) :
    0 ≤ weight H n ∧ weight H n ≤ 1/(3*(H : ℝ)) := by
  obtain ⟨a,b⟩ := mem_samples.mp m
  have p : 0 < (H : ℝ) := by exact_mod_cast h
  have i : (0 : ℝ) ≤ n := by exact_mod_cast a
  have j : 2*(n : ℝ)+1 ≤ 12*H := by exact_mod_cast (show 2*n+1 ≤ 12*H by omega)
  unfold weight
  constructor
  · exact div_nonneg (by linarith) (sq_nonneg _)
  field_simp
  linarith

theorem interval_mass {a b : ℤ} {f : ℤ → ℤ}
    (lo : 0 ≤ a) (ord : a ≤ b)
    (test : ∀ n ∈ samples H, f n < k ↔ a ≤ n ∧ n < b) :
    below H f k = triangle H (min (6*H) b) - triangle H (min (6*H) a) := by
  have eq : (samples H).filter (fun n => f n < k) = Ico (min (6*H) a) (min (6*H) b) := by
    ext n
    rw [mem_filter,mem_Ico]
    have := test n
    rw [mem_samples] at this ⊢
    omega
  rw [below,eq,weight_sum (by omega)]

#print axioms normalized
#print axioms interval_mass

end Cut.MixWeight
