import Cut.Rotate
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Fresh values for affine functions with sparse dependence. It is harmless
to ask for available entries at every change, including intermediate values
before the last change. At the last differing slope of two functions we
exclude a collision. -/

namespace Cut.Rotation.Fresh
open Finset

variable {V G : Type*}

theorem distinct_trials (T : Finset ℤ) (A B : Finset G) (f d : G → ℤ)
    (room : A.card * B.card < T.card) :
    ∃ t ∈ T, ∀ g ∈ A, ∀ h ∈ B, d g ≠ d h → f g + d g*t ≠ f h + d h*t := by
  classical
  let bad (p : G × G) := T.filter fun t => d p.1 ≠ d p.2 ∧
    f p.1 + d p.1*t = f p.2 + d p.2*t
  have one (p : G × G) : (bad p).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro u hu v hv
    obtain ⟨_,hne,he⟩ := mem_filter.mp hu
    obtain ⟨_,_,he'⟩ := mem_filter.mp hv
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    rw [sub_mul,sub_mul]
    omega
  have count : ((A ×ˢ B).biUnion bad).card < T.card := by
    apply lt_of_le_of_lt (card_biUnion_le_card_mul _ _ 1 (fun p _ => one p))
    rwa [card_product,Nat.mul_one]
  obtain ⟨t,ht,free⟩ := exists_mem_notMem_of_card_lt_card count
  exact ⟨t,ht,fun g hg h hh hd he => free
    (mem_biUnion.mpr ⟨(g,h),mem_product.mpr ⟨hg,hh⟩,mem_filter.mpr ⟨ht,hd,he⟩⟩)⟩

/-- At each coordinate the proposed trials only need to meet the availability
tests of those entries whose slope is nonzero. No independence of trials
at different coordinates is required. -/
theorem choose [DecidableEq V] (U : Finset V) (E : Finset G)
    (eval : G → (V → ℤ) → ℤ) (d : G → V → ℤ)
    (ok : G → ℤ → Prop) (same : G → G → Prop) (B : ℤ)
    (affine : ∀ i ∈ U, ∀ g ∈ E, ∀ v : V → ℤ, ∀ t : ℤ, v i = 0 →
      eval g (Function.update v i t) = eval g v + d g i * t)
    (pool : ∀ i ∈ U, ∀ v : V → ℤ, v i = 0 → (∀ j, Within B (v j)) →
      ∃ T : Finset ℤ, (E.filter fun g => d g i ≠ 0).card * E.card < T.card ∧
        ∀ t ∈ T, Within B t ∧ ∀ g ∈ E, d g i ≠ 0 → ok g (eval g v + d g i*t))
    (start : ∀ g ∈ E, ok g (eval g 0) ∨ ∃ i ∈ U, d g i ≠ 0)
    (separate : ∀ g ∈ E, ∀ h ∈ E, same g h → g ≠ h →
      eval g 0 ≠ eval h 0 ∨ ∃ i ∈ U, d g i ≠ d h i)
    (hb : 0 ≤ B) :
    ∃ v : V → ℤ, (∀ i, Within B (v i)) ∧ (∀ g ∈ E, ok g (eval g v)) ∧
      ∀ g ∈ E, ∀ h ∈ E, same g h → g ≠ h → eval g v ≠ eval h v := by
  classical
  have step (W : Finset V) (sub : W ⊆ U) :
      ∃ v : V → ℤ, (∀ i, Within B (v i)) ∧ (∀ i ∉ W, v i = 0) ∧
      (∀ g ∈ E, (ok g (eval g 0) ∨ ∃ i ∈ W, d g i ≠ 0) → ok g (eval g v)) ∧
      ∀ g ∈ E, ∀ h ∈ E,
        (eval g 0 ≠ eval h 0 ∨ ∃ i ∈ W, d g i ≠ d h i) → eval g v ≠ eval h v := by
    induction W using Finset.induction_on with
    | empty =>
      refine ⟨0,fun _ => ?_, by simp, by simp, by simp⟩
      simp [Within,hb]
    | @insert i W hi ih =>
      have hi' := sub (mem_insert_self i W)
      obtain ⟨v,hv,zero,available,diff⟩ := ih (fun _ hx => sub (mem_insert_of_mem hx))
      have h0 := zero i hi
      obtain ⟨T,ht,tests⟩ := pool i hi' v h0 hv
      obtain ⟨t,hm,avoid⟩ := distinct_trials T _ E (fun g => eval g v) (fun g => d g i) ht
      obtain ⟨hb',had⟩ := tests t hm
      refine ⟨Function.update v i t,?_,?_,?_,?_⟩
      · intro j
        by_cases h : j = i
        · subst j; simpa using hb'
        · rw [Function.update_of_ne h]; exact hv j
      · intro j hj
        simp only [mem_insert,not_or] at hj
        rw [Function.update_of_ne hj.1,zero j hj.2]
      · intro g hg he
        rw [affine i hi' g hg v t h0]
        by_cases h : d g i = 0
        · rw [h,zero_mul,add_zero]
          apply available g hg
          simpa [h] using he
        · exact had g hg h
      · intro g hg h hh he
        rw [affine i hi' g hg v t h0,affine i hi' h hh v t h0]
        by_cases hw : d g i = d h i
        · rw [hw]
          exact fun H => diff g hg h hh (by simpa [hw] using he) (add_right_cancel H)
        · by_cases hg' : d g i = 0
          · have hh' : d h i ≠ 0 := by omega
            exact Ne.symm (avoid h (mem_filter.mpr ⟨hh,hh'⟩) g hg (Ne.symm hw))
          · exact avoid g (mem_filter.mpr ⟨hg,hg'⟩) h hh hw
  obtain ⟨v,hv,_,available,diff⟩ := step U (by exact fun _ hx => hx)
  exact ⟨v,hv,fun g hg => available g hg (start g hg),
    fun g hg h hh he hn => diff g hg h hh (separate g hg h hh he hn)⟩

end Cut.Rotation.Fresh

#print axioms Cut.Rotation.Fresh.choose
