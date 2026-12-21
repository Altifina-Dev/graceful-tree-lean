import Cut.MixWeightCorrection
import Cut.MixWeightAnchor

/-! Conditional window outcomes consist of a complete tuple or a
pending anchor. The signed change and the projected mark measure
have exactly equal total weight. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

abbrev Outcome (path : Bool) := Tuple path ⊕ ℤ

namespace Correction
variable {path : Bool} {d : Draw} {D : Reserve path} {n : ℕ}

def support (d : Draw) (D : Reserve path) (e : ℤ) :=
  (d.window path e).supp.disjSum D.anchors

def mass (d : Draw) (D : Reserve path) (n : ℕ) (e : ℤ) : Outcome path → ℝ
  | .inl z => (d.window path e).mass z - adjustment d D n e z
  | .inr a => scale d.R n e * D.mark a

variable (K : Correction d D n)
include K

theorem mass_test (e : ℤ) (f : Outcome path → ℝ) :
    ∑ y ∈ support d D e, mass d D n e y * f y =
      (d.window path e).avg (fun z => f (.inl z)) -
      scale d.R n e * D.weight d.H (fun z => f (.inl z)) +
      scale d.R n e * D.rows (fun u => f (.inr u.a)) := by
  simp only [support,sum_disjSum,mass,sub_mul,sum_sub_distrib,mul_assoc]
  rw [K.adjust_sum e (fun z => f (.inl z)),
    ← mul_sum,D.mark_sum (fun a => f (.inr a))]
  rfl

theorem mass_norm (e : ℤ) : ∑ y ∈ support d D e, mass d D n e y = 1 := by
  have t := K.mass_test e (fun _ => 1)
  simp only [mul_one,Pick.Law.avg_const,Reserve.weight,Reserve.Valid.sum D K.valid,
    Reserve.total] at t
  exact t.trans (sub_add_cancel _ _)

theorem tuple_bounds {z : Tuple path} {e : ℤ} (hz : z ∈ (d.window path e).supp) :
    (d.window path e).mass z / 2 ≤ mass d D n e (.inl z) ∧
    mass d D n e (.inl z) ≤ 3/2*(d.window path e).mass z := by
  obtain ⟨l,u⟩ := abs_le.mp (K.adjustment_half hz)
  rw [mass]
  constructor <;> linarith

theorem mass_pos (e : ℤ) (y : Outcome path) (hy : y ∈ support d D e) :
    0 ≤ mass d D n e y := by
  rcases mem_disjSum.mp hy with ⟨z,hz,rfl⟩|⟨a,_,rfl⟩
  · have := (d.window path e).nonneg z hz
    linarith [(K.tuple_bounds hz).1]
  exact mul_nonneg (K.scale_bound e).1 (D.mark_nonneg K.valid a)

def law (e : ℤ) : Pick.Law (Outcome path) where
  supp := support d D e
  mass := mass d D n e
  nonneg := K.mass_pos e
  norm := K.mass_norm e

theorem avg (e : ℤ) (f : Outcome path → ℝ) :
    (K.law e).avg f = (d.window path e).avg (fun z => f (.inl z)) -
      scale d.R n e * D.weight d.H (fun z => f (.inl z)) +
      scale d.R n e * D.rows (fun u => f (.inr u.a)) :=
  K.mass_test e f

#print axioms avg
end Correction

end Cut.MixWeight
