import Cut.MixWeightWalk

/-! Elementary event estimates for finite laws. Comparisons are
only required on the support. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

open MixMenu (prob)

namespace Event
variable {A B I : Type*} (p : Pick.Law A)

theorem mono {F G : A → Prop} (h : ∀ x ∈ p.supp, F x → G x) :
    prob p F ≤ prob p G := by
  apply p.avg_mono
  intro x hx
  by_cases b : F x
  · rw [MixMenu.hit_true b,MixMenu.hit_true (h x hx b)]
  rw [MixMenu.hit_false b]
  unfold MixMenu.hit
  split <;> norm_num

theorem union (F G : A → Prop) :
    prob p (fun x => F x ∨ G x) ≤ prob p F + prob p G := by
  unfold prob
  rw [← Pick.Law.avg_add]
  apply p.avg_mono
  intro x _
  by_cases a : F x <;> by_cases b : G x <;> simp [a,b]

theorem cover {F G H : A → Prop} (h : ∀ x ∈ p.supp, F x → G x ∨ H x) :
    prob p F ≤ prob p G + prob p H := (mono p h).trans (union p G H)

theorem any (s : Finset I) (f : I → A → Prop) :
    prob p (fun x => ∃ i ∈ s, f i x) ≤ ∑ i ∈ s, prob p (f i) := by
  unfold prob
  rw [← Pick.Law.avg_sum p s (fun x i => MixMenu.hit (f i x))]
  apply p.avg_mono
  intro x _
  have n (i : I) (_ : i ∈ s) : 0 ≤ MixMenu.hit (f i x) := by
    unfold MixMenu.hit
    split <;> norm_num
  by_cases h : ∃ i ∈ s, f i x
  · rw [MixMenu.hit_true h]
    obtain ⟨i,hi,t⟩ := h
    rw [← MixMenu.hit_true t]
    exact single_le_sum n hi
  rw [MixMenu.hit_false h]
  exact sum_nonneg n

theorem many {F : A → Prop} (s : Finset I) (f : I → A → Prop) {b : ℝ}
    (h : ∀ x ∈ p.supp, F x → ∃ i ∈ s, f i x)
    (k : ∀ i ∈ s, prob p (f i) ≤ b) : prob p F ≤ s.card*b := by
  have t := sum_le_sum k
  rw [sum_const,nsmul_eq_mul] at t
  exact ((mono p h).trans (any p s f)).trans t

theorem member (s : Finset A) {b : ℝ} (k : ∀ x, p.mass x ≤ b) (hb : 0 ≤ b) :
    prob p (fun x => x ∈ s) ≤ s.card*b := by
  apply many p s (fun a x => x = a) (fun x _ hx => ⟨x,hx,rfl⟩)
  intro x _
  have eq : prob p (fun z => z = x) = p.avg (indicator x) := by
    exact p.avg_congr fun z _ => by by_cases h : z = x <;> simp [h,indicator]
  rw [eq,expectation_indicator]
  split
  · exact k _
  exact hb

theorem bind (q : A → Pick.Law B) (F : B → Prop) :
    prob (p.bind q) F = p.avg (fun x => prob (q x) F) := by
  simp only [prob,Pick.Law.avg_bind]

theorem map (q : A → B) (F : B → Prop) :
    prob (p.map q) F = prob p (fun x => F (q x)) := by
  simp only [prob,Pick.Law.avg_map]

#print axioms many
end Event

end Cut.MixWeight
