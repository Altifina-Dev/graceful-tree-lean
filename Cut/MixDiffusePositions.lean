import Cut.MixDiffuseRule
import Cut.MixMarkStore
import Mathlib.Tactic.FinCases

namespace Cut.MixDiffuse
open Finset MixWeight MixRepair MixMark
open scoped Classical
noncomputable section

variable {path : Bool} (i j : Pos path) (r : Row)

theorem at_label :
    Sum.inl (tuple path r i) ∈ useAll path (r.assets path) := by
  cases path
  · change Fin 2 at i
    fin_cases i <;> simp [mem_useAll,tuple,Row.assets,claim]
  change Fin 4 at i
  fin_cases i <;> simp [mem_useAll,tuple,Row.assets,claim]

theorem at_step (h : j.val = i.val+1) :
    Sum.inr |tuple path r j - tuple path r i| ∈ useAll path (r.assets path) := by
  cases path
  · change Fin 2 at i j
    fin_cases i <;> fin_cases j <;> first | (simp at h; done) |
      simp [mem_useAll,tuple,Row.assets,claim]
  change Fin 4 at i j
  fin_cases i <;> fin_cases j <;> first | (simp at h; done) |
    simp [mem_useAll,tuple,Row.assets,claim]

def resource (z : ℤ) : Resource := if i = j then .inl z else .inr |z|

theorem use_form (h : i = j ∨ j.val = i.val+1) :
    resource i j (form i j (tuple path r)) ∈ useAll path (r.assets path) := by
  by_cases e : i = j
  · simpa [resource,form,e] using at_label j r
  simpa [resource,form,e] using at_step i j r (h.resolve_left e)

#print axioms use_form

end
end Cut.MixDiffuse
