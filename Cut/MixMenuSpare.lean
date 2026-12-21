import Cut.MixMenuBundle

namespace Cut.MixMenu
open Finset Pick
open scoped Classical
noncomputable section

variable {X : Type*}

theorem prob_remove (p : Law X) (f g : X → Prop) (sub : ∀ x, g x → f x) :
    prob p (fun x => f x ∧ ¬g x) = prob p f - prob p g := by
  unfold prob
  rw [← Law.avg_sub]
  apply p.avg_congr
  intro x _
  by_cases h : g x
  · simp [h,sub _ h]
  simp [h]

namespace Bundle

variable {I A G V B S : Type*} [Fintype I] [Fintype S] [DecidableEq I]
    (p : Bundle I A G V B S) [Inhabited A] [Fintype G] [Fintype B]

theorem remaining (v : V) :
    prob (menus p.laws) (p.spare v) =
      prob (menus p.old) (p.accept v) - ∑ g ∈ p.through v, p.extra.demand g := by
  have within (x : State I A G B S) (h : ∃ g, v ∈ p.groups g ∧ p.given g x) :
      p.accept v (first x) := by
    obtain ⟨g,hg,u⟩ := h
    exact u.1 _ hg
  unfold spare
  rw [prob_remove (menus p.laws) _ _ within,p.used]
  exact congrArg (· - ∑ g ∈ p.through v, p.extra.demand g)
    ((keep_left p.old p.extra.laws).avg (fun x => hit (p.accept v x)))

theorem fits (c : V ⊕ G → ℝ)
    (raw : ∀ v, c (.inl v) + ∑ g ∈ p.through v, p.extra.demand g ≤
      prob (menus p.old) (p.accept v))
    (grouped : ∀ g, c (.inr g) ≤ p.extra.demand g)
    (z : V ⊕ G) :
    c z ≤ prob (menus p.laws) (p.ready z) := by
  cases z with
  | inl v => exact (le_sub_iff_add_le.mpr (raw v)).trans_eq (p.remaining v).symm
  | inr g => exact (grouped g).trans_eq (p.allocated g).symm

#print axioms remaining
#print axioms fits

end Bundle
end
end Cut.MixMenu
