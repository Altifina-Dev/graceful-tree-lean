import Cut.MixWeightRawScores

/-! A common scaling costs at most its discarded fraction of
each prefix. Every anchor in that prefix has its first coordinate
there and is counted with its own mark probability. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


namespace Reserve
variable {path : Bool} {D : Reserve path} {H : ℤ} {b : ℝ} (v : D.Valid H b)

include v

theorem anchor_in {a : ℤ} (ha : a ∈ D.anchors) : a ∈ ranks H := by
  obtain ⟨u,hu,rfl⟩ := D.mem_anchors.mp ha
  have h : MixRepair.Legal path (H-1) (u.assets path) := v.legal u hu
  rw [mem_ranks]
  cases path
  · have g := h.allowed (.anchor u.a u.a) (by simp [MixRepair.Row.assets])
    simp only [MixRepair.Asset.Allowed,Bool.false_eq_true,if_false] at g
    omega
  have g := h.allowed (.anchor u.a u.b) (by simp [MixRepair.Row.assets])
  simp only [MixRepair.Asset.Allowed,if_true] at g
  omega

theorem mark_cap (bound : ∀ a, D.mark a ≤ 1) (T : ℤ → Prop) {j : ℤ}
    (nn : 0 ≤ j) (sub : ∀ a ∈ ranks H, T a → a < j) :
    Plan.honestMarks D T ≤ j := by
  let s := D.anchors.filter T
  have m : s ⊆ ranks j := by
    intro a ha
    obtain ⟨x,y⟩ := mem_filter.mp ha
    have e := anchor_in v x
    exact mem_ranks.mpr ⟨(mem_ranks.mp e).1,sub _ e y⟩
  have t : Plan.honestMarks D T = ∑ a ∈ s, D.mark a := by
    rw [Plan.honestMarks,← D.mark_sum (fun a => MixMenu.hit (T a)),sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases h : T a <;> simp [h]
  rw [t]
  have z := sum_le_sum (s := s) (fun a _ => bound a)
  rw [sum_const,nsmul_eq_mul,mul_one] at z
  exact z.trans ((Nat.cast_le.mpr (card_le_card m)).trans_eq (rank_card nn))

theorem total_cap (bound : ∀ a, D.mark a ≤ 1) (h : 0 ≤ H) : D.total ≤ H := by
  simpa only [Plan.honestMarks,MixMenu.hit_true trivial] using
    mark_cap v bound (fun _ => True) h (fun _ m _ => (mem_ranks.mp m).2)

#print axioms mark_cap
#print axioms total_cap
end Reserve

end Cut.MixWeight
