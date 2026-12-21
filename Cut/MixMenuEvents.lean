import Cut.MixMenuScheme

/-!
Events with disjoint sets of inspected variables have product probabilities.
For alternative uses of one physical entry, the events are mutually
exclusive and the probabilities add.
-/

namespace Cut.MixMenu
open Finset Pick
open scoped Classical
noncomputable section

variable {I A X : Type*}

theorem prob_sum (p : Law A) (s : Finset X) (f : X → A → Prop)
    (ex : ∀ a ∈ p.supp, ∀ i ∈ s, ∀ j ∈ s, f i a → f j a → i = j) :
    prob p (fun a => ∃ j ∈ s, f j a) = ∑ j ∈ s, prob p (f j) := by
  unfold prob
  rw [← Law.avg_sum p s (fun a j => hit (f j a))]
  apply p.avg_congr
  intro a ha
  by_cases h : ∃ j ∈ s, f j a
  · rw [hit_true h]
    obtain ⟨i,hi,ok⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · exact (hit_true ok).symm
    intro j hj ne
    exact hit_false fun g => ne (ex _ ha _ hj _ hi g ok)
  rw [hit_false h]
  exact (sum_eq_zero fun j hj => hit_false fun g => h ⟨j,hj,g⟩).symm

def Uses (s : Finset I) (f : (I → A) → Prop) :=
  ∀ x y, (∀ i ∈ s, x i = y i) → (f x ↔ f y)

variable [DecidableEq I]

theorem Uses.all {js : Finset X} {t : X → Finset I}
    {f : X → (I → A) → Prop} (d : ∀ j ∈ js, Uses (t j) (f j)) :
    Uses (js.biUnion t) (fun x => ∀ j ∈ js, f j x) := by
  intro x y g
  exact forall_congr' fun j => forall_congr' fun hj =>
    d j hj x y fun i hi => g i (mem_biUnion.mpr ⟨j,hj,hi⟩)

theorem Uses.some {js : Finset X} {t : X → Finset I}
    {f : X → (I → A) → Prop} (d : ∀ j ∈ js, Uses (t j) (f j)) :
    Uses (js.biUnion t) (fun x => ∃ j ∈ js, f j x) := by
  intro x y g
  exact exists_congr fun j => and_congr_right fun hj =>
    d j hj x y fun i hi => g i (mem_biUnion.mpr ⟨j,hj,hi⟩)

variable [Fintype I]

theorem prob_prod (p : I → Law A) (s : Finset X) (t : X → Finset I)
    (f : X → (I → A) → Prop) (h : ∀ i ∈ s, Uses (t i) (f i))
    (d : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (t i) (t j)) :
    prob (menus p) (fun a => ∀ j ∈ s, f j a) = ∏ j ∈ s, prob (menus p) (f j) := by
  have fac (a : I → A) : hit (∀ j ∈ s, f j a) = ∏ i ∈ s, hit (f i a) := by
    by_cases ok : ∀ j ∈ s, f j a
    · exact (hit_true ok).trans (prod_eq_one fun i hi => hit_true (ok _ hi)).symm
    rw [hit_false ok]
    push Not at ok
    obtain ⟨i,hi,ne⟩ := ok
    exact (prod_eq_zero hi (show hit (f i a) = 0 from hit_false ne)).symm
  unfold prob
  simp_rw [fac]
  apply menus_prod p s t (fun i a => hit (f i a)) _ d
  intro i hi x _ y _ e
  exact congrArg hit (propext (h i hi x y e))

end
end Cut.MixMenu
