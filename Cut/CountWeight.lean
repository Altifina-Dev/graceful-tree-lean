import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite weighted count of the possible displacement vectors.
Both signs of a displacement are allowed. The scalar estimate
telescopes, without using an infinite sum. -/

noncomputable section
namespace Cut.Count
open Finset Real
open scoped Classical

def mass (a : ℝ) (i : ℕ) := exp (-((i : ℝ)/a))

theorem sum_mass {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    ∑ i ∈ range n, mass a i ≤ 2*a := by
  have pos : 0 < a := by linarith
  have step (i : ℕ) : mass a i ≤ (a+1) * (mass a i - mass a (i+1)) := by
    have grow : mass a (i+1) * exp (1/a) = mass a i := by
      unfold mass
      rw [← exp_add,Nat.cast_succ,add_div]
      ring_nf
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1/a))
      (show 0 ≤ mass a (i+1) from (exp_pos _).le)
    rw [grow] at h
    have h' := mul_le_mul_of_nonneg_left h pos.le
    have mul : a*(1/a+1) = 1+a := by rw [mul_add,mul_one,one_div,mul_inv_cancel₀ pos.ne']
    rw [mul_left_comm a,mul] at h'
    linarith
  refine (sum_le_sum (s := range n) (fun i _ => step i)).trans ?_
  rw [← mul_sum,sum_range_sub']
  have zero : mass a 0 = 1 := by simp [mass]
  rw [zero]
  have z : 0 ≤ mass a n := (exp_pos _).le
  nlinarith

def weight (a : ℝ) (i : ℤ) := mass a i.natAbs

theorem weight_pos (a : ℝ) (i : ℤ) : 0 < weight a i := exp_pos _

theorem weight_total {a : ℝ} (ha : 1 ≤ a) (s : Finset ℤ) :
    ∑ i ∈ s, weight a i ≤ 4*a := by
  let L := s.sup Int.natAbs + 1
  let g (i : ℤ) := (decide (i < 0), i.natAbs)
  have hg : Function.Injective g := by
    intro x y he
    simp only [g,Prod.mk.injEq,decide_eq_decide] at he
    omega
  have sub : s.image g ⊆ (univ : Finset Bool) ×ˢ range L := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Int.natAbs) hi))⟩
  let w (e : Bool × ℕ) := mass a e.2
  have eq : ∑ i ∈ s, weight a i = ∑ e ∈ s.image g, w e := by
    rw [sum_image hg.injOn]
    rfl
  rw [eq]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => (exp_pos _).le)).trans ?_
  change ∑ i ∈ (univ : Finset Bool) ×ˢ range L, mass a i.2 ≤ 4*a
  rw [sum_product]
  change ∑ _x : Bool, ∑ y ∈ range L, mass a y ≤ 4*a
  rw [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  linarith [sum_mass ha L]

#print axioms weight_total

end Cut.Count
