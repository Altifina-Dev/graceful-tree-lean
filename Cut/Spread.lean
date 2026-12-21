import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Section 4. Correct one marginal at a time by spreading its error
along a finite subset of the kernel. Every previously enforced marginal
is preserved. -/
namespace Cut.Spread

open Finset

variable {V : Type*} [AddCommGroup V]

abbrev Mass (V : Type*) := (V → ℝ) → ℝ

noncomputable def avg (U : Finset V) (w : Mass V) : Mass V :=
  fun f => (∑ u ∈ U, w (fun x => f (x+u))) / U.card

structure Rule (V : Type*) [AddCommGroup V] where
  form : V →+ ℤ
  shifts : Finset V
  has : shifts.Nonempty
  ker : ∀ u ∈ shifts, form u = 0

def EqualAt (f : V →+ ℤ) (w z : Mass V) :=
  ∀ g : ℤ → ℝ, w (g ∘ f) = z (g ∘ f)

noncomputable def addRule (ν w : Mass V) (a : Rule V) : Mass V :=
  w + avg a.shifts ν - avg a.shifts w

noncomputable def smooth (ν : Mass V) : List (Rule V) → Mass V
  | [] => 0
  | a :: as => addRule ν (smooth ν as) a

theorem avg_fixed (a : Rule V) (w : Mass V) : EqualAt a.form (avg a.shifts w) w := by
  intro g
  have he (u : V) (hu : u ∈ a.shifts) :
      (fun x => (g ∘ a.form) (x+u)) = g ∘ a.form := by
    funext x; simp [a.ker u hu]
  unfold avg
  rw [sum_congr rfl (fun u hu => congrArg w (he u hu)),sum_const,nsmul_eq_mul]
  have hn : (a.shifts.card:ℝ) ≠ 0 := by exact_mod_cast a.has.card_pos.ne'
  field_simp

theorem avg_equal {f : V →+ ℤ} {w z : Mass V} (h : EqualAt f w z) (U : Finset V) :
    EqualAt f (avg U w) (avg U z) := by
  intro g
  unfold avg
  congr 1
  apply sum_congr rfl
  intro u _
  simpa only [Function.comp_def,map_add] using h (fun y => g (y+f u))

theorem marginals (ν : Mass V) (as : List (Rule V)) (a : Rule V) (ha : a ∈ as) :
    EqualAt a.form (smooth ν as) ν := by
  induction as with
  | nil => simp at ha
  | cons b as ih =>
    intro g
    simp only [smooth,addRule,Pi.sub_apply,Pi.add_apply]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [avg_fixed a ν g,avg_fixed a (smooth ν as) g]; ring
    · rw [ih ha g,avg_equal (ih ha) b.shifts g]; ring

variable [DecidableEq V]

noncomputable def atPoint (y : V) (x : V) : ℝ := if x = y then 1 else 0

def Bounded (w : Mass V) (B : ℝ) := ∀ y, |w (atPoint y)| ≤ B

theorem avg_bounded {w : Mass V} {B : ℝ} (h : Bounded w B) (a : Rule V) :
    Bounded (avg a.shifts w) B := by
  intro y
  have hn : (0:ℝ) < a.shifts.card := by exact_mod_cast a.has.card_pos
  unfold avg
  rw [abs_div,abs_of_pos hn,div_le_iff₀ hn,mul_comm,← nsmul_eq_mul,← sum_const]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply sum_le_sum
  intro u _
  have ht : (fun x => atPoint y (x+u)) = atPoint (y-u) := by
    funext x; simp [atPoint,eq_sub_iff_add_eq]
  rw [ht]
  exact h _

theorem point_bound (ν : Mass V) (B : ℝ) (as : List (Rule V))
    (h : ∀ a ∈ as, Bounded (avg a.shifts ν) B) :
    Bounded (smooth ν as) ((2^as.length-1)*B) := by
  induction as with
  | nil => simp [smooth,Bounded]
  | cons a as ih =>
    have hw := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    intro y
    simp only [smooth,addRule,Pi.sub_apply,Pi.add_apply,List.length_cons,pow_succ]
    apply le_trans (abs_sub ..)
    apply le_trans (add_le_add (abs_add_le ..) le_rfl)
    apply le_trans (add_le_add (add_le_add (hw y) (h a (List.mem_cons_self ..) y))
      (avg_bounded hw a y))
    exact le_of_eq (by ring)

end Cut.Spread

#print axioms Cut.Spread.marginals
#print axioms Cut.Spread.point_bound
