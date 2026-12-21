import Cut.MixPlaceScale

/-!
The demand of a group is at most the number of contacts at its
site times the largest probability of one label there. The site
capacities add up using the unused proportion of contacts.
-/

namespace Cut.MixPlace
open MixWeight MixSelect MixRepair Finset
open MixMenu (prob)
open scoped Classical
noncomputable section

variable {V J C W S : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
    [Fintype S] {M B : ℕ} {P : Plan V J C W path}
namespace Setting
variable (s : Setting P S M B)
    [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def contacts (v : S) := univ.filter (fun x => Edge.contact x (s.site v) ∈ P.s)

def share (v : S) := ((s.contacts v).card : ℝ) / P.d.H

omit [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype S] in
theorem share_pos (v : S) : 0 ≤ s.share v := by
  have := P.d.h
  unfold share
  positivity

theorem bound_site (g : Group M B s.site) :
    s.sheet.table.demand (.inr g) ≤
      ∑ x ∈ s.contacts g.s, P.weight (P.L.comp x) (P.vertexEvent x g.y) := by
  rw [s.sheet.paired]
  refine (s.upper (buy P s.site · · g) (fun _ _ _ _ h => (mem_buy P s.site).mp h)).trans ?_
  refine P.global_cover (s.contacts g.s) P.L.comp _ (fun x => P.vertexEvent x g.y) ?_
  intro i z _ t
  obtain ⟨x,b,c,a,d⟩ := t
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,c⟩,P.mem_block.mp b,P.U.not_held_live a,d⟩

theorem contact_price {γ : ℝ}
    (rate : ∀ x, 1 + 8*P.d.p.labelRate (P.L.role x) + P.increase*P.d.H ≤ γ)
    (g : Group M B s.site) : s.sheet.table.demand (.inr g) ≤ γ*s.share g.s := by
  have h : (0:ℝ) < P.d.H := by exact_mod_cast P.d.h
  refine (s.bound_site g).trans (le_trans (b := ∑ _x ∈ s.contacts g.s, γ/P.d.H)
    (sum_le_sum ?_) ?_)
  · intro x _
    refine (P.row_vertex _ _ _).trans ?_
    apply (le_div_iff₀ h).mpr
    rw [add_mul,div_mul_cancel₀ _ h.ne']
    exact rate x
  rw [sum_const,nsmul_eq_mul,share]
  exact le_of_eq (by ring)

theorem covered {r : ℕ} (c : MixMenu.Rates (MixMark.width r)) {β γ ξ : ℝ}
    (thin : (c.θ+c.ψ)*(MixMark.width r:ℝ) ≤ ξ)
    (room : (∑ v, ((s.contacts v).card : ℝ))*β ≤ P.d.H)
    (bp : 0 ≤ β) (slack : γ ≤ (1-6*ξ)*β)
    (rate : ∀ x, 1 + 8*P.d.p.labelRate (P.L.role x) + P.increase*P.d.H ≤ γ) :
    LibraryAccess.Caps c C s.site s.sheet.table s.share β γ ξ := by
  refine ⟨thin,s.share_pos,?_,bp,slack,s.contact_price rate⟩
  have h : (0:ℝ) < P.d.H := by exact_mod_cast P.d.h
  unfold share
  simp_rw [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_le_one h]
  exact room

#print axioms covered

end Setting
end
end Cut.MixPlace
