import Cut.MixPlaceLate

/-!
Choose the tolerances in the order required by the opening.
The order threshold m is the only one depending on the size K
of a regular component. All thresholds are natural numbers.
-/

namespace Cut.MixPlace
open MixSupply MixClose MixWeight MixInput
open scoped Classical
noncomputable section

universe v

theorem instances_of {r : ℕ} (scales : ∀ M : ℤ, 10^21 ≤ M → MixMark.Scale M (M / 10^12) r)
    (p bias d : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ Δ : ℕ, ∃ z : ℕ, 0 < z ∧ ∀ L q : ℕ,
    ∃ t : ℕ, 0 < t ∧ ∀ K : ℕ, ∃ m : ℕ, 0 < m ∧ Applies.{v} p bias d c Δ z L q t K m := by
  obtain ⟨α,slack,thin,spare⟩ := supply_slack p
  obtain ⟨τ,rate,small,tiny⟩ := windows_rate bias slack (by positivity : 0 < 2*α)
  obtain ⟨c,mod⟩ := modest r slack rate
  obtain ⟨δ,acc⟩ := accuracy c d
  obtain ⟨ε,pos,et,lo,hi⟩ := precision_rate slack acc.pos
  obtain ⟨j,jp,cost⟩ := roster_reciprocal pos
  refine ⟨j,jp,fun Δ => ?_⟩
  obtain ⟨z,zp,cash⟩ := roster_reciprocal (late_pos Δ c.pos acc.pos)
  exact ⟨z,zp,apply_late scales slack thin spare rate small tiny mod acc pos et lo hi cost cash⟩

theorem instances (p bias d : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ Δ : ℕ, ∃ z : ℕ, 0 < z ∧ ∀ L q : ℕ,
    ∃ t : ℕ, 0 < t ∧ ∀ K : ℕ, ∃ m : ℕ, 0 < m ∧ Applies.{v} p bias d c Δ z L q t K m :=
  instances_of (r := MixMark.ratio) (fun _ => MixMark.standard) p bias d

#print axioms instances

end
end Cut.MixPlace
