import Cut.MixDiffuseRule
import Mathlib.Data.Fintype.Prod

/-!
Only the labels and signed successive differences have to be
preserved. The correction for a set of rows needs a single common
direction with sufficient room in every coordinate.
-/

namespace Cut.MixDiffuse
open Finset MixWeight Spread
open scoped Classical
noncomputable section

variable {path : Bool} {K : ℕ} {up : Bool} {H : ℤ}

def required (i j : Pos path) := i = j ∨ j.val = i.val+1

def indices (path : Bool) :=
  univ.filter (fun a : Pos path × Pos path => required a.1 a.2)

def rules (path : Bool) (K : ℕ) (up : Bool) :=
  (indices path).toList.map (fun a => rule a.1 a.2 K up)

theorem mem_rules {r : Rule (Tuple path)} :
    r ∈ rules path K up ↔ ∃ i j : Pos path, required i j ∧ rule i j K up = r := by
  simp [rules,indices]

theorem short (path : Bool) (K : ℕ) (up : Bool) : (rules path K up).length ≤ 16 := by
  rw [rules,List.length_map,length_toList]
  apply (card_filter_le _ _).trans
  rw [card_univ,Fintype.card_prod]
  cases path <;> simp [Pos,arity]

def Room (H : ℤ) (K : ℕ) (up : Bool) (x : Tuple path) :=
  ∀ i, if up then 0 ≤ x i ∧ x i + 16*K < H else 16*K ≤ x i ∧ x i < H

theorem reach {D : Finset (Tuple path)} {as : List (Rule (Tuple path))}
    (scope : as ⊆ rules path K up) {z : Tuple path} (hz : z ∈ cover D as) :
    ∃ x ∈ D, ∀ i, if up then x i ≤ z i ∧ z i ≤ x i + (as.length : ℤ)*K
      else z i ≤ x i ∧ x i ≤ z i + (as.length : ℤ)*K := by
  induction as generalizing z with
  | nil => exact ⟨z,hz,fun i => by simp⟩
  | cons r rs ih =>
    obtain ⟨i,j,_,rfl⟩ := mem_rules.mp (scope List.mem_cons_self)
    have sub : rs ⊆ rules path K up := fun _ ha => scope (List.mem_cons_of_mem _ ha)
    have e : ((rule i j K up :: rs).length : ℤ)*K = (rs.length : ℤ)*K + K := by
      rw [List.length_cons]; push_cast; ring
    rcases mem_union.mp hz with h|h
    · obtain ⟨x,hx,c⟩ := ih sub h
      refine ⟨x,hx,fun a => ?_⟩
      specialize c a
      rw [e]
      cases up <;> simp only [Bool.false_eq_true,if_false,if_true] at c ⊢ <;> omega
    obtain ⟨⟨y,u⟩,m,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,c⟩ := ih sub (mem_product.mp m).1
    refine ⟨x,hx,fun a => ?_⟩
    have b := moves i j K up u (mem_product.mp m).2 a
    specialize c a
    rw [e]
    cases up <;> simp [side] at b c ⊢ <;> omega

theorem fits {D : Finset (Tuple path)} (h : ∀ x ∈ D, Room H K up x) :
    cover D (rules path K up) ⊆ box path H := by
  intro z hz
  obtain ⟨x,hx,c⟩ := reach (List.Subset.refl _) hz
  have b : ((rules path K up).length : ℤ)*K ≤ 16*K :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast short path K up) (by positivity)
  apply mem_box.mpr
  intro i
  have a := h x hx i
  specialize c i
  rw [mem_ranks]
  cases up <;> simp only [Bool.false_eq_true,if_false,if_true] at a c <;> omega

#print axioms fits

end
end Cut.MixDiffuse
