import Cut.BalanceDepthAvoid
import Cut.BalanceDepthSigns
import Mathlib.Tactic.Ring

/-!
Each signed comparison involves two demands. For it to vary at x,
one of the two belongs to x's block, whose demand count is bounded.
-/

namespace Cut.BalanceDepth
open Finset

def losses (L h : ℕ) := 64 * capacity L * h

namespace Frame

variable {V : Type*} {C : Type*} [DecidableEq V] [Fintype V] [DecidableEq C]
  {f : Frame V C} {S : ℤ} {L h : ℕ}

private abbrev Eqn (V : Type*) := (Row V × Bool) × (Row V × Bool)

private def discrepancy (p : Eqn V) (t : V → ℤ) :=
  p.1.1.signed p.1.2 t - p.2.1.signed p.2.2 t

private def slope (p : Eqn V) (x : V) :=
  p.1.1.coeff p.1.2 x - p.2.1.coeff p.2.2 x

private noncomputable def family (f : Frame V C) := f.rows.toFinset ×ˢ (univ : Finset Bool)

private theorem active (u : f.Good S L) (c : f.Counts h) (x : V) :
    ((f.family ×ˢ f.family).filter (fun p => slope p x ≠ 0)).card ≤ losses L h := by
  let loc := (f.localRows (f.block x)).toFinset ×ˢ (univ : Finset Bool)
  have size : f.family.card ≤ 8*h*2 := by
    rw [family,card_product,card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_right _ (f.rows.toFinset_card_le.trans c.size)
  have left : loc.card ≤ capacity L * 2 := by
    unfold loc
    rw [card_product,card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (u.local_size _))
  have sub : ((f.family ×ˢ f.family).filter (fun p => slope p x ≠ 0)) ⊆
      (loc ×ˢ f.family) ∪ (f.family ×ˢ loc) := by
    intro p hp
    obtain ⟨m,nz⟩ := mem_filter.mp hp
    obtain ⟨b,d⟩ := mem_product.mp m
    by_cases e : p.1.1.coeff p.1.2 x = 0
    · have n : p.2.1.coeff p.2.2 x ≠ 0 := by unfold slope at nz; omega
      exact mem_union_right _ (mem_product.mpr ⟨b,mem_product.mpr ⟨List.mem_toFinset.mpr
        (Row.local_coeff u _ _ (List.mem_toFinset.mp (mem_product.mp d).1) n), mem_univ _⟩⟩)
    exact mem_union_left _ (mem_product.mpr ⟨mem_product.mpr ⟨List.mem_toFinset.mpr
      (Row.local_coeff u _ _ (List.mem_toFinset.mp (mem_product.mp b).1) e),mem_univ _⟩,d⟩)
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [card_product loc f.family,card_product f.family loc]
  apply (Nat.add_le_add (Nat.mul_le_mul left size) (Nat.mul_le_mul size left)).trans
  unfold losses
  exact le_of_eq (by ring)

theorem Good.assign (u : f.Good S L) (c : f.Counts h)
    (z : V → Finset ℤ) (room : ∀ x, losses L h < (z x).card) :
    ∃ t, (∀ x, t x ∈ z x) ∧ ∀ l, (f.used t l).Nodup := by
  have law (p : Eqn V) (t : V → ℤ) (x : V) (a : ℤ) :
      discrepancy p (Function.update t x a) =
      discrepancy p t + slope p x * (a-t x) := by
    unfold discrepancy slope
    rw [Row.linear,Row.linear,sub_mul]
    omega
  obtain ⟨t,m,g⟩ := avoid (f.family ×ˢ f.family) z discrepancy slope law
    (fun x => lt_of_le_of_lt (active u c x) (room x))
  refine ⟨t,m,fun l => (u.nodup.filter _).map_on ?_⟩
  intro r hr s hs e
  obtain ⟨p,hp⟩ := List.mem_filter.mp hr
  obtain ⟨q,hq⟩ := List.mem_filter.mp hs
  obtain ⟨a,ha⟩ := Row.realize r t
  obtain ⟨b,hb⟩ := Row.realize s t
  apply Row.forced u p q ((beq_iff_eq.mp hp).trans (beq_iff_eq.mp hq).symm) e (a := a) (b := b)
  have ex : ((r,a),(s,b)) ∈ f.family ×ˢ f.family := by simp [family,p,q]
  have zero : discrepancy ((r,a),(s,b)) t = 0 := by
    simp [discrepancy,ha,hb,e]
  exact fun w => sub_eq_zero.mp (g _ ex zero w)

#print axioms Good.assign

end Frame
end Cut.BalanceDepth
