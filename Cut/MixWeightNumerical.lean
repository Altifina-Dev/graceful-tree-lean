import Cut.MixWeightSeparate

/-! The two readings of a contact recover the site by
subtraction. The number of surviving ungrouped contacts at
that single site suffices to bound the remaining pair cost. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def atSite (T : ℤ → Finset V) (i : C) (j l : ℤ) (z : Result V W) :=
  ∃ x ∈ T (j-l), P.L.comp x = i ∧ P.indexEvent x j z

theorem at_site {x : V} {u j l : ℤ} {T : ℤ → Finset V} {i : C} {z : Result V W}
    (m : x ∈ T u) (a : Sum.inl x ∈ P.traces i) (h : P.indexEvent x j z)
    (g : P.edgeEvent (.contact x u) l z) : P.atSite T i j l z := by
  have t := g.2
  rw [Edge.read,h.2] at t
  exact ⟨x,by rwa [show j-l = u by omega],P.mem_left.mp a,h⟩

theorem separate_or_site {T : ℤ → Finset V} {i : C} {j l : ℤ} {z : Result V W}
    {a b : V ⊕ Edge V} (ma : a ∈ P.traces i) (mb : b ∈ P.traces i)
    (n : AllowedPair T a b) (h : P.shows a j z) (g : P.shows b l z) :
    P.separate i j l z ∨ P.atSite T i j l z ∨ P.atSite T i l j z := by
  by_cases e : ∃ x u, a = .inl x ∧ b = .inr (.contact x u)
  · obtain ⟨x,u,rfl,rfl⟩ := e
    exact .inr (.inl (P.at_site (n.2.1 x u rfl rfl) ma h g))
  by_cases f : ∃ x u, b = .inl x ∧ a = .inr (.contact x u)
  · obtain ⟨x,u,rfl,rfl⟩ := f
    exact .inr (.inr (P.at_site (n.2.2 x u rfl rfl) mb g h))
  exact .inl ⟨a,ma,b,mb,⟨n.1,fun x u t r => (e ⟨x,u,t,r⟩).elim,
    fun x u t r => (f ⟨x,u,t,r⟩).elim⟩,h,g⟩

def pairCost (c : ℝ) (k n : ℕ) :=
  P.independentCost c k + (n*P.singleCost + n*P.singleCost)

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem site_total {T : ℤ → Finset V} {n : ℕ} (size : ∀ u, (T u).card ≤ n) (j l : ℤ) :
    ∑ i, P.weight i (P.atSite T i j l) ≤ n*P.singleCost := by
  apply le_trans (P.global_cover (T (j-l)) P.L.comp _ (fun x => P.indexEvent x j)
    (fun _ _ _ h => h))
  have b := sum_le_sum (s := T (j-l)) (fun x _ =>
    P.single_trace (P.L.comp x) (P.mem_left.mpr rfl) j)
  rw [sum_const,nsmul_eq_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast size (j-l)) P.single_nonneg)

theorem numerical_pair {c : ℝ} (rate : Rate P.d P.D (Fintype.card W) c)
    {k : ℕ} (size : P.Bounded k) {T : ℤ → Finset V} {n : ℕ}
    (small : ∀ u, (T u).card ≤ n) (F : C → Result V W → Prop) (j l : ℤ)
    (h : ∀ i, ∀ z ∈ P.rows i, F i z →
      ∃ a ∈ P.traces i, ∃ b ∈ P.traces i, AllowedPair T a b ∧
        P.shows a j z ∧ P.shows b l z) :
    ∑ i, P.weight i (F i) ≤ P.pairCost c k n := by
  have b := add_le_add (P.separate_total rate size j l)
    (add_le_add (P.site_total small j l) (P.site_total small l j))
  rw [← sum_add_distrib,← sum_add_distrib] at b
  apply le_trans _ b
  refine sum_le_sum fun i _ => ?_
  apply le_trans _ (add_le_add le_rfl (P.weight_add i _ _))
  apply le_trans _ (P.weight_add i _ _)
  apply P.weight_mono
  intro z hz t
  obtain ⟨a,ma,b,mb,m,u,v⟩ := h i z hz t
  exact P.separate_or_site ma mb m u v

#print axioms component_numeric
#print axioms numerical_pair
end Plan

end Cut.MixWeight
