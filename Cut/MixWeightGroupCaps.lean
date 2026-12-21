import Cut.MixWeightPlenty

/-! A positive supply of vertices without a contact leaves room
for all the listed sites together. The same constants cover
arbitrarily small demands. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

variable {S : Type*} [Fintype S] (site : S → ℤ)

theorem site_count (inj : Function.Injective site) (A : Finset V)
    (free : ∀ x ∈ A, ∀ a, Edge.contact x a ∉ P.s) :
    (∑ i, (univ.filter (fun x => Edge.contact x (site i) ∈ P.s)).card) + A.card ≤
      Fintype.card V := by
  let f (i : S) := univ.filter (fun x => Edge.contact x (site i) ∈ P.s)
  have simple : Set.PairwiseDisjoint (univ : Finset S) f := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x h g
    apply ne
    apply inj
    exact card_le_one.mp (P.order.contact x)
      _ (mem_contactsAt.mpr (mem_filter.mp h).2) _ (mem_contactsAt.mpr (mem_filter.mp g).2)
  have other : Disjoint (univ.biUnion f) A := by
    apply disjoint_left.mpr
    intro x h m
    obtain ⟨i,_,t⟩ := mem_biUnion.mp h
    exact free x m _ (mem_filter.mp t).2
  rw [← card_biUnion simple,← card_union_of_disjoint other]
  exact card_le_univ _

namespace Precision
variable {P} {u : ℕ} {ε α ξ : ℝ} (h : P.Precision ε u) (many : P.d.p.Plenty α)
include h many

theorem grouped (room : 10000*ε ≤ α) (x : V) :
    1+8*P.d.p.labelRate (P.L.role x)+P.increase*P.d.H ≤ 1+α/4 := by
  linarith only [room,many.label_rate (P.L.role x),h.increase,h.pos]

theorem share (room : 10000*ε ≤ α) (inj : Function.Injective site)
    (A : Finset V) (free : ∀ x ∈ A, ∀ a, Edge.contact x a ∉ P.s)
    (large : 2*α*P.d.H ≤ (A.card : ℝ)) :
    (∑ i, ((univ.filter (fun x => Edge.contact x (site i) ∈ P.s)).card : ℝ))*(1+α/2)
      ≤ P.d.H := by
  have t := Nat.cast_le (α := ℝ) |>.mpr (P.site_count site inj A free)
  rw [Nat.cast_add,Nat.cast_sum] at t
  have le : (∑ i, ((univ.filter (fun x => Edge.contact x (site i) ∈ P.s)).card : ℝ))
      ≤ (1-α)*P.d.H := by
    linarith only [t,large,h.vertices,mul_le_mul_of_nonneg_right room P.Hpos.le,
      mul_pos h.pos P.Hpos]
  have pos := many.pos
  have scale : (1-α)*(1+α/2) ≤ 1 := by nlinarith
  apply le_trans (mul_le_mul_of_nonneg_right le (by positivity))
  linarith only [mul_le_mul_of_nonneg_right scale P.Hpos.le]

omit h [Fintype S] in
theorem slack (thin : 0 ≤ ξ) (cost : 48*ξ ≤ α) :
    1+α/4 ≤ (1-6*ξ)*(1+α/2) := by
  linarith only [cost,mul_le_mul_of_nonneg_left many.small thin,thin]

#print axioms grouped
#print axioms share
#print axioms slack
end Precision
end Plan

end Cut.MixWeight
