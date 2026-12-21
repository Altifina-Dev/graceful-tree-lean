import Cut.PickConcLaw
import Cut.PickTable

/-!
One independent proposal with an idle option. The idle probability
accounts for the difference between the total rate and the clock size.
-/

namespace Cut.Pick.Table
open Finset
open scoped Classical

variable {V R : Type*} [DecidableEq V] (P : Table V R)

structure Draw (r : R → ℝ) (m : ℕ) (p : Law (Option R)) : Prop where
  allowed : ∀ e, some e ∈ p.supp → e ∈ P.rows
  calc_avg : ∀ f : Option R → ℝ, m * (p.avg f - f none) =
    ∑ e ∈ P.rows, r e * (f (some e) - f none)

omit [DecidableEq V] in
theorem draw_exists (r : R → ℝ) {m : ℕ} (hm : 0 < m)
    (rates : ∀ e ∈ P.rows, 0 ≤ r e) (room : ∑ e ∈ P.rows, r e ≤ m) :
    ∃ p, P.Draw r m p := by
  let D := P.rows.image (@some R)
  have no : none ∉ D := by simp [D]
  have sm (g : Option R → ℝ) :
      ∑ a ∈ D, g a = ∑ e ∈ P.rows, g (some e) := by
    exact sum_image (fun _ _ _ _ he => Option.some.inj he)
  let w : Option R → ℝ := fun o => match o with
    | none => (m : ℝ) - ∑ e ∈ P.rows, r e
    | some e => r e
  have total : ∑ a ∈ insert none D, w a = (m : ℝ) := by
    rw [sum_insert no,sm]
    simp [w]
  have pos : 0 < (m : ℝ) := by exact_mod_cast hm
  let p : Law (Option R) := {
    supp := insert none D
    mass := fun o => w o / m
    nonneg := by
      intro o ho
      apply div_nonneg _ pos.le
      rcases mem_insert.mp ho with eq|h
      · subst o
        exact sub_nonneg.mpr room
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact rates _ he
    norm := by simp only [div_eq_mul_inv,← sum_mul,total,mul_inv_cancel₀ pos.ne'] }
  refine ⟨p,?_,?_⟩
  · intro e h
    change some e ∈ insert none D at h
    simpa [D] using h
  · intro f
    have mul : m * p.avg f = ∑ a ∈ insert none D, w a * f a := by
      rw [Law.avg,mul_sum]
      apply sum_congr rfl
      intro a _
      change (m : ℝ) * (w a / m * f a) = _
      rw [← mul_assoc,mul_div_cancel₀ _ pos.ne']
    rw [mul_sub,mul,sum_insert no,sm]
    simp only [w,mul_sub,sum_sub_distrib,← sum_mul]
    ring

end Cut.Pick.Table
