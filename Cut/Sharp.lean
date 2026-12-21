import Cut.Sine

/-! The two measurements with the sharp coefficient for a fixed arm bound. -/

namespace Cut.Spider
open List

variable {as : Arms} {c N a L : ℕ}

theorem gap_le_two (hL : 2 ≤ L) : gap L ≤ 2 := by
  have h := sharp_return hL (xs := [1]) (by simp; omega)
  norm_num [mass,bridge] at h
  exact h

theorem sharp_forest (hL : 2 ≤ L) (w : ℕ → ℤ) (c : ℕ) (hc : w c = 0)
    (len : ∀ xs ∈ as, xs.length < L) :
    gap L * (mass (as.flatten.map w) : ℝ) + (mass ((links c as).map (weight w)) : ℝ) ≤
      4 * (mass (as.flatten.map w) : ℝ) := by
  induction as with
  | nil => simp [links,mass]
  | cons xs as ih =>
    obtain ⟨hl,rest⟩ := forall_mem_cons.mp len
    have h : links c (xs :: as) = chain c xs ++ links c as := rfl
    have h₁ := expand_arm w xs c
    rw [hc] at h₁
    have h₂ : (bridge 0 (xs.map w) 0 : ℝ) + (mass ((chain c xs).map (weight w)) : ℝ)
        ≤ 4 * (mass (xs.map w) : ℝ) := by
      exact_mod_cast (show bridge 0 (xs.map w) 0 + mass ((chain c xs).map (weight w)) ≤
        4 * mass (xs.map w) by linarith only [h₁])
    rw [flatten_cons,h,map_append,map_append,mass_append,mass_append]
    push_cast
    linarith only [ih rest,h₂,sharp_return hL (xs := xs.map w) (by rwa [length_map])]

theorem sharp_numeric {g X Y Z H t : ℝ}
    (hg : g ≤ 2) (ht : 0 ≤ t) (hh : 0 ≤ H)
    (hx : 3*X = t*(t+1)*(2*t+1)) (hy : 6*Y = 2*t*(2*t+1)*(4*t+1))
    (hf : g*X + Z ≤ 4*X) (hr : Y ≤ Z + 4*t^2*H) :
    g*(t+1) ≤ 3*(1+2*H) := by
  rcases ht.eq_or_lt with h | h
  · rw [← h]
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < t*(2*t+1) by positivity)
  have he : 4*X-Y = t*(2*t+1) := by linarith only [hx,hy]
  nlinarith only [congrArg (g * ·) hx, he,hf,hr,mul_nonneg ht hh]

theorem sharp_measure {t : ℕ} (hL : 2 ≤ L)
    (len : ∀ xs ∈ as, xs.length < L) (w r : ℕ → ℤ) (bad : Pair → Bool)
    (hc : w c = 0)
    (hx : 3 * mass (as.flatten.map w) = (t : ℤ)*(t+1)*(2*t+1))
    (hy : 6 * mass (((links c as).map length).map r) = 2*(t : ℤ)*(2*t+1)*(4*t+1))
    (hn : ∀ e ∈ links c as, 0 ≤ r (length e))
    (ht : ∀ e ∈ links c as, r (length e) ≤ 2*(t : ℤ))
    (hs : ∀ e ∈ links c as, bad e = false → r (length e) ≤ weight w e) :
    gap L * ((t : ℝ)+1) ≤ 3 * (1+2*(((links c as).filter bad).length : ℝ)) := by
  refine sharp_numeric (Y := (mass (((links c as).map length).map r) : ℝ)) (gap_le_two hL)
    (by positivity) (by positivity) ?_ ?_ (sharp_forest hL w c hc len) ?_
  · exact_mod_cast hx
  · exact_mod_cast hy
  · exact_mod_cast compare _ _ _ _ _ hn ht hs

theorem outer_sharp (h : Labeled as c N) (hl : 2 ≤ L)
    (len : ∀ xs ∈ as, xs.length < L) :
    gap L *((min c (N-c) : ℕ) + 1 : ℝ) ≤ 3 := by
  have hc : c < N+1 := mem_range.mp (h.vertices.mem_iff.mp (mem_cons_self ..))
  let t := min c (N-c)
  have ht : 2*t ≤ N := by unfold t; omega
  have hw : outer N t c = 0 := by unfold outer ramp t; omega
  have hx := outer_mass ht
  rw [← h.vertex_mass hw] at hx
  have hy := long_mass ht
  rw [← mass_perm h.edges] at hy
  have H := sharp_measure hl len _ _ (fun _ => false) hw hx hy
    (by intros; unfold long ramp; omega) (by intros; unfold long ramp; omega)
    (fun _ he _ => outer_edge (h.ends he).1 (h.ends he).2)
  simpa [t] using H

theorem inner_sharp (h : Labeled as c N) (ha : a ≤ N) (hl : 2 ≤ L)
    (len : ∀ xs ∈ as, xs.length < L) :
    gap L *((fromCut c a (N+1) : ℝ)+1) ≤ 3 * (1+2*(missed as c a : ℝ)) := by
  have hc : c < N+1 := mem_range.mp (h.vertices.mem_iff.mp (mem_cons_self ..))
  let t := fromCut c a (N+1)
  have hh : t ≤ a ∧ a+t ≤ N+1 ∧ 2*t ≤ N := by unfold t fromCut; split <;> omega
  have hw : inner a t c = 0 := by unfold inner ramp t fromCut rev; split <;> omega
  have hx := inner_mass hh.1 hh.2.1
  rw [← h.vertex_mass hw] at hx
  have hy := short_mass hh.2.2
  rw [← mass_perm h.edges] at hy
  exact sharp_measure hl len _ _ (same a) hw hx hy (by intros; unfold short ramp; omega)
    (by intros; unfold short ramp; omega) (fun _ _ he => inner_edge he)

theorem sharp (h : Labeled as c N) (ha : a ≤ N) (hl : 2 ≤ L)
    (len : ∀ xs ∈ as, xs.length < L) :
    gap L * ((pairs as : ℝ) + 1) ≤ (gap L + 6) * (1 + (missed as c a : ℝ)) := by
  have h₁ := outer_sharp h hl len
  have h₂ := inner_sharp h ha hl len
  have h₃ : (pairs as : ℝ) ≤ (min c (N-c) : ℕ) + (fromCut c a (N+1) : ℝ) +
      (missed as c a : ℝ) := by exact_mod_cast reach h ha
  have hp := gap_pos hl
  nlinarith only [h₁,h₂,hp,mul_le_mul_of_nonneg_left h₃ hp.le]

end Cut.Spider

#print axioms Cut.Spider.sharp
