import Cut.SpiderGraph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The sharper return estimate from Section 17. The positive sine weights
are used only at the internal indices of an arm. -/

namespace Cut.Spider
open List Real

noncomputable def angle (L : ℕ) := π / (L:ℝ)
noncomputable def s (L i : ℕ) := sin ((i:ℝ) * angle L)
noncomputable def ratio (L i : ℕ) := s L (i+1) / s L i
noncomputable def gap (L : ℕ) := 2 - 2 * cos (angle L)

variable {L i : ℕ}

theorem gap_sin (L : ℕ) : gap L = 4 * sin (angle L / 2)^2 := by
  unfold gap
  rw [sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  ring

theorem angle_end (hL : 0 < L) : (L:ℝ) * angle L = π := by
  unfold angle
  field_simp

theorem s_pos (hi : 0 < i) (hl : i < L) : 0 < s L i := by
  have hL : 0 < L := by omega
  have hp : 0 < angle L := by unfold angle; positivity
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  exact (mul_lt_mul_of_pos_right (show (i:ℝ) < L by exact_mod_cast hl) hp).trans_eq
    (angle_end hL)

theorem gap_pos (hL : 2 ≤ L) : 0 < gap L := by
  have h : 0 < angle L / 2 := by unfold angle; positivity
  have he : angle L / 2 < π := by
    have H := angle_end (show 0 < L by omega)
    have h' : (2:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  rw [gap_sin]
  have hs := sin_pos_of_pos_of_lt_pi h he
  positivity

theorem ratio_nonneg (hi : 0 < i) (hl : i < L) : 0 ≤ ratio L i := by
  refine div_nonneg ?_ (s_pos hi hl).le
  rcases lt_or_eq_of_le (show i+1 ≤ L from hl) with h | h
  · exact (s_pos (by omega) h).le
  · change i+1 = L at h
    rw [h,s,angle_end (by omega),sin_pi]

theorem recurrence (L i : ℕ) : s L i + s L (i+2) =
    2 * cos (angle L) * s L (i+1) := by
  have h : s L i = sin (((i+1 : ℕ):ℝ)*angle L - angle L) := by
    unfold s
    congr 1
    push_cast
    ring
  have h' : s L (i+2) = sin (((i+1 : ℕ):ℝ)*angle L + angle L) := by
    unfold s
    congr 1
    push_cast
    ring
  rw [h,h',sin_sub,sin_add,s]
  ring

theorem start_ratio (hL : 2 ≤ L) : 1 + (1 - ratio L 1) = gap L := by
  have h := recurrence L 0
  rw [show s L 0 = 0 by simp [s], zero_add] at h
  have hp := s_pos (i := 1) (by decide) hL
  unfold ratio gap
  rw [show (1:ℕ)+1 = 0+2 from rfl, h, mul_div_cancel_right₀ _ hp.ne']
  ring

theorem pair_energy (hi : 0 < i) (hl : i+1 < L) (x y : ℝ) :
    (1-ratio L i)*x^2 + gap L*y^2 ≤
      (x-y)^2 + (1-ratio L (i+1))*y^2 := by
  have ha := s_pos hi (show i < L by omega)
  have hb := s_pos (show 0 < i+1 by omega) hl
  have he : gap L = 2 - (s L i / s L (i+1) + ratio L (i+1)) := by
    unfold gap ratio
    rw [← add_div,show i+1+1 = i+2 by omega,recurrence,mul_div_cancel_right₀ _ hb.ne']
  rw [he]
  have hw : ratio L i * x^2 + (s L i / s L (i+1))*y^2 - 2*x*y =
      (s L (i+1)*x - s L i*y)^2 / (s L i*s L (i+1)) := by
    unfold ratio
    field_simp
    ring
  have hn := div_nonneg (sq_nonneg (s L (i+1)*x - s L i*y)) (mul_pos ha hb).le
  linarith only [hw, hn]

theorem tail_energy (x : ℤ) (xs : List ℤ) (hi : 0 < i) (hl : i + xs.length < L) :
    (1 - ratio L i) * (x:ℝ)^2 + gap L * (mass xs : ℝ) ≤
      (bridge x xs 0 : ℝ) := by
  induction xs generalizing x i with
  | nil =>
    have h := ratio_nonneg hi (show i < L by simpa using hl)
    simp only [mass,map_nil,sum_nil,Int.cast_zero,mul_zero,add_zero,bridge,sub_zero,
      Int.cast_pow]
    nlinarith only [mul_nonneg h (sq_nonneg (x:ℝ))]
  | cons y ys ih =>
    rw [length_cons] at hl
    have H := ih y (i := i+1) (by omega) (by omega)
    rw [mass_cons,bridge]
    push_cast
    linarith only [H,pair_energy hi (show i+1 < L by omega) x y]

theorem sharp_return (hL : 2 ≤ L) {xs : List ℤ} (h : xs.length < L) :
    gap L * (mass xs : ℝ) ≤ (bridge 0 xs 0 : ℝ) := by
  cases xs with
  | nil => simp [mass,bridge]
  | cons x xs =>
    rw [length_cons] at h
    have H := tail_energy x xs (i := 1) (by decide) (show 1+xs.length < L by omega)
    rw [mass_cons,bridge]
    push_cast
    have h₀ := congrArg (fun z : ℝ => z * (x:ℝ)^2) (start_ratio hL)
    linarith only [h₀,H]

end Cut.Spider

#print axioms Cut.Spider.sharp_return
