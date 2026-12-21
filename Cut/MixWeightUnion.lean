import Cut.MixWeightLists

/-! Accounting for all requests with a fixed reading. The upper
estimate tolerates any further row restriction. The exact sum is
available when a row has at most one witness. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W A : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)
variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem weight_add (i : C) (F G : Result V W → Prop) :
    P.weight i (fun z => F z ∨ G z) ≤ P.weight i F + P.weight i G := by
  rw [P.weight_eq,P.weight_eq,P.weight_eq]
  exact Event.cover _ (fun _ _ h => h.2.imp (fun a => ⟨h.1,a⟩) (fun b => ⟨h.1,b⟩))

theorem weight_cover (i : C) (s : Finset A) {F : Result V W → Prop}
    (G : A → Result V W → Prop)
    (h : ∀ z ∈ P.rows i, F z → ∃ a ∈ s, G a z) :
    P.weight i F ≤ ∑ a ∈ s, P.weight i (G a) := by
  simp only [P.weight_eq]
  apply le_trans _ (Event.any _ s (fun a z => P.Screen i z ∧ G a z))
  apply Event.mono
  intro z hz t
  obtain ⟨a,m,k⟩ := h z (P.mem_rows.mpr ⟨hz,t.1⟩) t.2
  exact ⟨a,m,t.1,k⟩

theorem weight_count (i : C) (s : Finset A) (G : A → Result V W → Prop)
    (u : ∀ z ∈ P.rows i, ∀ a ∈ s, ∀ b ∈ s, G a z → G b z → a = b) :
    P.weight i (fun z => ∃ a ∈ s, G a z) = ∑ a ∈ s, P.weight i (G a) := by
  simp only [weight]
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro z hz
  rw [← mul_sum]
  apply congrArg (_ * ·)
  by_cases b : ∃ a ∈ s, G a z
  · rw [MixMenu.hit_true b]
    obtain ⟨a,ma,h⟩ := b
    rw [sum_eq_single_of_mem a ma]
    · exact (MixMenu.hit_true h).symm
    intro b mb n
    exact MixMenu.hit_false (fun k => n (u z hz b mb a ma k h))
  rw [MixMenu.hit_false b]
  exact (sum_eq_zero (fun a ha => MixMenu.hit_false (fun h => b ⟨a,ha,h⟩))).symm

theorem fiber_total (s : Finset A) (owner : A → C) (G : A → Result V W → Prop) :
    (∑ i, ∑ a ∈ s with owner a = i, P.weight i (G a)) =
      ∑ a ∈ s, P.weight (owner a) (G a) := by
  apply Eq.trans _ (sum_fiberwise_of_maps_to (s := s) (t := univ)
    (fun a _ => mem_univ (owner a)) (fun a => P.weight (owner a) (G a)))
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2])

theorem global_cover (s : Finset A) (owner : A → C) (F : C → Result V W → Prop)
    (G : A → Result V W → Prop)
    (h : ∀ i, ∀ z ∈ P.rows i, F i z → ∃ a ∈ s, owner a = i ∧ G a z) :
    ∑ i, P.weight i (F i) ≤ ∑ a ∈ s, P.weight (owner a) (G a) := by
  rw [← P.fiber_total s owner G]
  refine sum_le_sum fun i _ => P.weight_cover _ _ G ?_
  intro z hz t
  obtain ⟨a,ma,e,g⟩ := h i z hz t
  exact ⟨a,mem_filter.mpr ⟨ma,e⟩,g⟩

#print axioms weight_count
#print axioms global_cover
end Plan

end Cut.MixWeight
