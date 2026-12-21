import Cut.MixWeightRequest

/-! Joint estimates retain one factor for every specified outside
label, complete position or pending anchor. They hold conditional
on all common offsets, hence also for the simultaneous law. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

structure Pattern (V W : Type*) (path : Bool) where
  fixed : Finset V
  labels : V → ℤ
  used : Finset W
  requests : W → Request path

variable {V J C W : Type*} {L : Layout V J C} {path : Bool} {d : Draw} {D : Reserve path}

namespace Pattern
variable (P : Pattern V W path)

def size := P.fixed.card + ∑ w ∈ P.used, (P.requests w).size

def test (z : Proposal V W path) :=
  (∏ x ∈ P.fixed, hit (P.labels x) (z.outer x)) *
  ∏ w ∈ P.used, (P.requests w).test (z.windows w)

theorem nonneg (z : Proposal V W path) : 0 ≤ P.test z :=
  mul_nonneg (prod_nonneg fun _ _ => by unfold hit; split <;> norm_num)
    (prod_nonneg fun _ _ => Request.test_pos _ _)

def Good := ∀ w ∈ P.used, 0 < (P.requests w).size

end Pattern

namespace Windows
variable (U : Windows L path W)
variable [Fintype W] [DecidableEq W] (K : Correction d D (Fintype.card W))

theorem choices_bound (e : C → ℤ) (P : Pattern V W path) (nz : P.Good)
    {B : ℝ} (h : 3/2*(1/(d.H : ℝ)) ≤ B)
    (a : ∀ x, 3/(Fintype.card W : ℝ)*D.mark x ≤ B) :
    (U.choices K e).avg (fun z => ∏ w ∈ P.used, (P.requests w).test (z w)) ≤
      B^(∑ w ∈ P.used, (P.requests w).size) := by
  let p := fun w => K.law (U.center e w)
  have eq := read_set p P.used id (fun _ _ _ _ t => t) (fun w => (P.requests w).test)
  rw [← prod_pow_eq_pow_sum,choices]
  apply le_trans eq.le
  exact prod_le_prod
    (fun w _ => (p w).avg_nonneg (fun _ _ => Request.test_pos _ _))
    (fun w hw => (Request.test_le K _ _).trans
      (Request.power_bound (d := d) _ (nz _ hw) h a))

variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]

theorem conditional_bound (e : C → ℤ) (P : Pattern V W path) (nz : P.Good)
    {B : ℝ} (h : 3/2*(1/(d.H : ℝ)) ≤ B)
    (a : ∀ x, 3/(Fintype.card W : ℝ)*D.mark x ≤ B)
    (r : 1/span d.R ≤ B) :
    (U.conditionalLaw K e).avg P.test ≤ B^P.size := by
  have pos := span_pos d.r
  have b : 0 ≤ B := (show 0 ≤ 1/span d.R by positivity).trans r
  simp only [conditionalLaw,Pick.Law.avg_bind,Pick.Law.avg_map,Pattern.test,
    Pick.Law.avg_const_mul,Pick.Law.avg_mul,Pattern.size,pow_add]
  exact mul_le_mul ((L.shifted_bound d e P.fixed P.labels).trans
    (pow_le_pow_left₀ (by positivity) r P.fixed.card))
      (U.choices_bound K e P nz h a)
      ((U.choices K e).avg_nonneg (fun _ _ => prod_nonneg fun _ _ => Request.test_pos _ _))
      (by positivity)

variable [Fintype C] [DecidableEq C]

theorem joint_bound (P : Pattern V W path) (nz : P.Good)
    {B : ℝ} (h : 3/2*(1/(d.H : ℝ)) ≤ B)
    (a : ∀ x, 3/(Fintype.card W : ℝ)*D.mark x ≤ B)
    (r : 1/span d.R ≤ B) :
    (U.proposals K).avg P.test ≤ B^P.size := by
  rw [proposals,Pick.Law.avg_bind]
  exact Pick.Law.avg_le _ fun e _ => U.conditional_bound K e P nz h a r

#print axioms joint_bound
end Windows

end Cut.MixWeight
