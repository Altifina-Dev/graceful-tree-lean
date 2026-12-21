import Cut.MixWeightProduct

/-! Counting assignments by extension. After fixing one set of
coordinates, a new coordinate has a bounded list of alternatives,
possibly depending on all previous values. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Codes
variable {I : Type*} [DecidableEq I]

def project (t : Finset I) (f : I → ℤ) := fun i => if i ∈ t then f i else 0
def records (s : Finset (I → ℤ)) (t : Finset I) := s.image (project t)

theorem project_insert (t : Finset I) (i : I) (f : I → ℤ) :
    project (insert i t) f = Function.update (project t f) i (f i) := by
  funext j
  by_cases e : j = i
  · subst j
    simp [project]
  rw [Function.update_of_ne e]
  simp [project,e]

theorem extend (s : Finset (I → ℤ)) (t : Finset I) (i : I)
    (c : (I → ℤ) → Finset ℤ) {k : ℕ} (limit : ∀ f, (c f).card ≤ k)
    (mem : ∀ f ∈ s, f i ∈ c (project t f)) :
    (records s (insert i t)).card ≤ (records s t).card * k := by
  let ext (u : I → ℤ) := (c u).image (fun a => Function.update u i a)
  have incl : records s (insert i t) ⊆ (records s t).biUnion ext := by
    intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem (project t) hf,
      mem_image.mpr ⟨f i,mem _ hf,(project_insert t i f).symm⟩⟩
  apply (card_le_card incl).trans
  apply card_biUnion_le.trans
  simpa only [sum_const,smul_eq_mul] using
    sum_le_sum (s := records s t) (f := fun u => (ext u).card) (g := fun _ => k)
      (fun u _ => card_image_le.trans (limit u))

theorem unconstrained (s : Finset (I → ℤ)) (t : Finset I) (range : Finset ℤ)
    (b : ∀ f ∈ s, ∀ i ∈ t, f i ∈ range) :
    (records s t).card ≤ range.card^t.card := by
  induction t using Finset.induction_on with
  | empty =>
    rw [card_empty,pow_zero]
    have incl : records s ∅ ⊆ {fun _ => 0} := by
      intro g hg
      obtain ⟨f,_,rfl⟩ := mem_image.mp hg
      apply mem_singleton.mpr
      funext i
      simp [project]
    exact (card_le_card incl).trans_eq (card_singleton _)
  | @insert i t hi ih =>
    rw [card_insert_of_notMem hi,pow_succ]
    exact (extend s t i (fun _ => range) (fun _ => le_rfl)
      (fun f hf => b f hf _ (mem_insert_self _ _))).trans
      (Nat.mul_le_mul_right _ (ih (fun f hf j hj => b f hf _ (mem_insert_of_mem hj))))

#print axioms unconstrained
end Codes

end Cut.MixWeight
