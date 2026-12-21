import Cut.Symmetry
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Arrange each column around its mean using only integer arithmetic. -/
namespace Cut.Rotation

open List

def Within (B a : ℤ) := -B ≤ a ∧ a ≤ B

theorem Within.neg {a B : ℤ} (h : Within B a) : Within B (-a) :=
  by unfold Within at *; omega

def excess (D U x : ℤ) := D*x - U

theorem both_signs (f : ℤ → ℤ) (xs : List ℤ) (hn : xs ≠ [])
    (c : ℤ) (hc : c + (xs.map f).sum = 0) :
    ∃ x ∈ xs, (0 ≤ c ∧ f x ≤ 0) ∨ (c ≤ 0 ∧ 0 ≤ f x) := by
  by_contra! h
  have pos (g : ℤ → ℤ) (ys : List ℤ) (hy : ys ≠ [])
      (hp : ∀ y ∈ ys, 0 < g y) : 0 < (ys.map g).sum := by
    induction ys with
    | nil => exact False.elim (hy rfl)
    | cons y ys ih =>
      rw [map_cons,sum_cons]
      have := hp y (mem_cons_self ..)
      by_cases he : ys = []
      · subst ys; simpa
      · exact add_pos this (ih he (fun z hz => hp z (mem_cons_of_mem _ hz)))
  rcases le_total 0 c with hd | hd
  · have := pos f xs hn (by intro x hx; have := h x hx; omega)
    omega
  · have hh := pos (fun x => -f x) xs hn (by intro x hx; have := h x hx; change 0 < -f x; omega)
    have he : (xs.map (fun x => -f x)).sum = -(xs.map f).sum := by
      clear * - f
      induction xs with
      | nil => simp
      | cons x xs ih => simp [ih,add_comm]
    omega

theorem reorder (f : ℤ → ℤ) (B c : ℤ) (xs : List ℤ)
    (hc : c + (xs.map f).sum = 0) (h0 : Within B c)
    (h : ∀ x ∈ xs, Within B (f x)) :
    ∃ ys : List ℤ, ys.Perm xs ∧ ∀ i, Within B (c + ((ys.take i).map f).sum) := by
  by_cases hn : xs = []
  · subst xs; exact ⟨[],Perm.refl _,fun i => by simpa using h0⟩
  obtain ⟨x,hx,hs⟩ := both_signs f xs hn c hc
  have hx' := h x hx
  have step : Within B (c+f x) := by unfold Within at *; omega
  have he := perm_cons_erase hx
  have ht := (he.map f).sum_eq
  rw [map_cons,sum_cons] at ht
  obtain ⟨ys,hy,hb⟩ := reorder f B (c+f x) (xs.erase x) (by omega) step
    (fun z hz => h z (mem_of_mem_erase hz))
  refine ⟨x::ys, (hy.cons x).trans he.symm, ?_⟩
  rintro (_|i)
  · simpa using h0
  · simpa only [take_succ_cons,map_cons,sum_cons,←add_assoc] using hb i
termination_by xs.length
decreasing_by
  have hl := (perm_cons_erase hx).length_eq
  rw [length_cons] at hl
  omega

theorem excess_sum (D U : ℤ) (xs : List ℤ) :
    (xs.map (excess D U)).sum = D * xs.sum - xs.length * U := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [map_cons,sum_cons,ih,length_cons,sum_cons,excess]
    push_cast
    ring

theorem bounded_sum (K : ℤ) (xs : List ℤ) (h : ∀ x ∈ xs, Within K x) :
    Within (xs.length * K) xs.sum := by
  induction xs with
  | nil => simp [Within]
  | cons x xs ih =>
    have hu := h x (mem_cons_self ..)
    have hv := ih (fun z hz => h z (mem_cons_of_mem _ hz))
    rw [sum_cons,length_cons,Nat.cast_succ,add_mul,one_mul]
    unfold Within at *
    omega

theorem balanced_requests {K : ℤ} {s : ℕ} {U : ℤ} {xs : List ℤ}
    (hs : xs.length = s) (hu : xs.sum = U) (h : ∀ x ∈ xs, Within K x) :
    ∃ ys : List ℤ, ys.Perm xs ∧
      ∀ i ≤ s, Within (2 * s * K) (s * (ys.take i).sum - i * U) := by
  have ht := bounded_sum K xs h
  rw [hs,hu] at ht
  have ht' : 0 ≤ (s:ℤ)*K := by unfold Within at ht; omega
  have hb (x : ℤ) (hx : x ∈ xs) : Within (2*s*K) (excess s U x) := by
    obtain ⟨hl,hr⟩ := h x hx
    have := mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg s)
    have := mul_le_mul_of_nonneg_left hr (Int.natCast_nonneg s)
    unfold Within excess at *
    constructor <;> linarith
  obtain ⟨ys,hy,hi⟩ := reorder _ _ 0 xs (by rw [excess_sum,hs,hu]; ring)
    (by unfold Within; constructor <;> linarith) hb
  refine ⟨ys,hy,fun i he => ?_⟩
  simpa only [zero_add,excess_sum,length_take,hy.length_eq,hs,min_eq_left he] using hi i

end Cut.Rotation

#print axioms Cut.Rotation.balanced_requests
