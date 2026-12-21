import Cut.MixWeightRawTuple
import Cut.MixWeightFreshTuple

/-! Any specified set of repaired representatives receives one
factor per index. Only the changes inside that set are exposed.
The bound is uniform in the size of the ambient component. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def spec (s : Finset V) (f : V → ℤ) (z : Result V W) :=
  ∀ x ∈ s, P.U.repr z.pending x = x ∧ z.label x = f x

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem repaired_tuple {c : ℝ} (b : Rate P.d P.D (Fintype.card W) c)
    (s : Finset V) (f : V → ℤ) :
    prob P.repaired (P.spec s f) ≤ (12*c/P.d.H)^s.card := by
  rw [repaired,Event.map]
  let G (t : Finset V) := New t f (P.rawSpec (s \ t) f)
  rw [show 12*c/P.d.H = 2*(6*c/P.d.H) by ring]
  apply split_set _ _ _ G
  · intro q h m
    refine ⟨s ∩ q.changed,inter_subset_left,?_,?_⟩
    · intro x hx
      obtain ⟨a,n⟩ := mem_sdiff.mp hx
      have u := P.unchanged h (x := x) (fun k => n (mem_inter.mpr ⟨a,k⟩))
      exact ⟨(P.U.repr_agree u.2.1).symm.trans (m _ a).1,u.1.symm.trans (m _ a).2⟩
    intro x hx
    obtain ⟨a,g⟩ := mem_inter.mp hx
    exact ⟨g,(m _ a).2⟩
  intro t ht
  have pos := P.d.h
  have r : 1 ≤ c := b.pos
  have v : 0 < c := by linarith
  have small : P.cost ≤ 6*c/P.d.H := by
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have old : 2*(c/P.d.H) ≤ 6*c/P.d.H := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  apply (P.fresh_tuple t f (P.rawSpec (s \ t) f)).trans
  have k := (P.raw_tuple b (s \ t) f).trans
    (pow_le_pow_left₀ (by positivity) old _)
  have g := mul_le_mul (pow_le_pow_left₀ P.cost_nonneg small t.card) k
    (MixMenu.prob_bounds _ _).1 (by positivity)
  rw [← pow_add,add_comm t.card,card_sdiff_add_card_eq_card ht] at g
  exact g

#print axioms repaired_tuple
end Plan

end Cut.MixWeight
