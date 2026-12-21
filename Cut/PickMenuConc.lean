import Cut.PickMenuSteps
import Cut.PickConcLinear

/-!
Bounded differences for simultaneous selection from finite menus.
-/

namespace Cut.Pick

open Finset
noncomputable section

variable {I A J : Type*} [DecidableEq I] [Fintype I] (p : I → Law A)

variable (s : Finset J) (f : J → (I → A) → ℝ)
    {C U B H ε t : ℝ} {a k : ℕ}
    (bd : ∀ i, ∀ x ∈ (menus p).supp, ∀ y ∈ (menus p).supp,
      (∀ k, k ≠ i → x k = y k) → ∀ j ∈ s, |f j x - f j y| ≤ C)

include bd

theorem menus_linear (hH : 1 ≤ H) (len : (Fintype.card I:ℝ) ≤ U*H)
    (num : (s.card:ℝ) ≤ B*H^k) (u : 0 ≤ U) (b : 0 ≤ B)
    (eps : 0 < ε) (big : concThreshold U C B k ε ≤ H) :
    ∃ x ∈ (menus p).supp, ∀ j ∈ s, |f j x - (menus p).avg (f j)| ≤ ε*H := by
  let l := (univ : Finset I).toList
  have n : (l.length:ℝ) ≤ U*H := by simpa [l] using len
  obtain ⟨x,hx,h⟩ := concentrate_linear (expose p l) s
    (fun _ x => x ∈ (menus p).supp)
    (remaining p f l) (baseline p) (baseline_mem p)
    (expose_keep p l) (fun i hi x _ j _ => expose_mean p f l i hi x j)
    (expose_jump p s f l bd) hH n num u b eps big
  refine ⟨x,hx,fun j hj => ?_⟩
  simpa only [remaining,List.drop_length,List.drop_zero,draw,Law.avg_point] using h j hj

theorem menus_power (pos : 0 < H) (len : (Fintype.card I:ℝ) ≤ U*H)
    (num : (s.card:ℝ) ≤ B*H^k) (b : 0 ≤ B)
    (big : 1 ≤ t) (scale : H ≤ t^a) :
    ∃ x ∈ (menus p).supp, ∀ j ∈ s,
      |f j x - (menus p).avg (f j)| ≤ (U*C^2+((a*k+1:ℕ):ℝ)*((2*B+1)*t))*H.sqrt := by
  let l := (univ : Finset I).toList
  have n : (l.length:ℝ) ≤ U*H := by simpa [l] using len
  obtain ⟨x,hx,h⟩ := concentrate_power (expose p l) s
    (fun _ x => x ∈ (menus p).supp)
    (remaining p f l) (baseline p) (baseline_mem p)
    (expose_keep p l) (fun i hi x _ j _ => expose_mean p f l i hi x j)
    (expose_jump p s f l bd) pos n num b big scale
  refine ⟨x,hx,fun j hj => ?_⟩
  simpa only [remaining,List.drop_length,List.drop_zero,draw,Law.avg_point] using h j hj

#print axioms menus_linear
#print axioms menus_power

end
end Cut.Pick
