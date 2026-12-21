import Cut.MixWeightWindowDemand

/-! A specification at one window can require a pending anchor or
prescribe any subset of the positions of a complete tuple. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

inductive Request (path : Bool)
  | complete (s : Finset (Pos path)) (v : Tuple path)
  | anchor (a : ℤ)

namespace Request
variable {path : Bool} {d : Draw} {D : Reserve path} {n : ℕ}

def test : Request path → Outcome path → ℝ
  | .complete s v => Outcome.full (fun t => ∏ i ∈ s, hit (v i) (t i))
  | .anchor a => Outcome.pending (hit a)

def size : Request path → ℕ
  | .complete s _ => s.card
  | .anchor _ => 1

def cost (H : ℤ) (D : Reserve path) (n : ℕ) : Request path → ℝ
  | .complete s _ => 3/2*(1/(H : ℝ))^s.card
  | .anchor a => 3/(n : ℝ)*D.mark a

theorem test_pos (p : Request path) (t : Outcome path) : 0 ≤ p.test t := by
  cases p <;> cases t <;> simp only [test,Outcome.full,Outcome.pending]
  · exact prod_nonneg fun _ _ => by unfold hit; split <;> norm_num
  · exact le_rfl
  · exact le_rfl
  unfold hit
  split <;> norm_num

theorem test_le (K : Correction d D n) (p : Request path) (e : ℤ) :
    (K.law e).avg p.test ≤ p.cost d.H D n := by
  cases p with
  | anchor a =>
    rw [test,K.pending,cost]
    exact mul_le_mul_of_nonneg_right (K.scale_bound e).2 (D.mark_nonneg K.valid _)
  | complete s v =>
    rw [test,cost]
    apply (K.full_le _ _ (fun z _ => prod_nonneg fun _ _ => by
      unfold hit; split <;> norm_num)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h := read_set (fun _ : Pos path => d.entry e) s id
      (fun _ _ _ _ eq => eq) (fun i => hit (v i))
    simp only [id_eq] at h
    rw [Draw.window,h,← prod_const]
    exact prod_le_prod (fun i _ => atomAt_nonneg _ id (v i))
      (fun i _ => d.entry_upper e (v i))

theorem power_bound (p : Request path) (nz : 0 < p.size)
    {B : ℝ} (h : 3/2*(1/(d.H : ℝ)) ≤ B) (a : ∀ x, 3/(n : ℝ)*D.mark x ≤ B) :
    p.cost d.H D n ≤ B^p.size := by
  cases p with
  | anchor x => simpa only [cost,size,pow_one] using a x
  | complete s v =>
    have dh := d.h
    have low : (3/2 : ℝ) ≤ (3/2 : ℝ)^s.card := by
      exact le_self_pow₀ (by norm_num) (Nat.ne_of_gt nz)
    apply le_trans _ (pow_le_pow_left₀ (by positivity) h s.card)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right low (by positivity)

#print axioms test_le
end Request

end Cut.MixWeight
