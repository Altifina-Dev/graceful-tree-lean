import Cut.MixWeightNumerical

/-! The two end-strip estimates supplied by the opening.
The tolerance ε is a small fraction of the final tolerance and
u is the shortest prefix at which coverage is tested. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


variable {H R : ℤ} {u G b : ℕ} {ε : ℝ} {labels bills : Finset ℤ}

structure Spacing (labels bills : Finset ℤ) (H R : ℤ) (u G b : ℕ) (ε : ℝ) : Prop where
  pos : 0 < ε
  tiny : 30000*ε ≤ 1
  room : (u : ℤ) ≤ H
  burden : (b : ℝ)+16 ≤ ε*u
  space : 1 ≤ ε*G
  radius : (R : ℝ) ≤ ε*u
  range : ∀ x ∈ labels, x < H
  cost : bills.card ≤ b
  low : ∀ j : ℕ, (labels.filter (fun x => x < (j : ℤ))).card ≤ b + 16*(j/G+1)
  high : ∀ j : ℕ, (labels.filter (fun x => H-1-(j : ℤ) < x)).card ≤ b + 16*(j/G+1)

namespace Spacing
variable (s : Spacing labels bills H R u G b ε)
include s

theorem cut : ε*u ≤ ε*H :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast s.room) s.pos.le

theorem positive : 0 < H := by
  have t := s.burden.trans s.cut
  have n : 0 < (H : ℝ) := pos_of_mul_pos_right (by linarith [Nat.cast_nonneg (α := ℝ) b]) s.pos.le
  exact_mod_cast n

theorem side {j : ℕ} (a : u ≤ j) :
    ((b + 16*(j/G+1) : ℕ) : ℝ) ≤ 17*(ε*j) := by
  have h := s.burden.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) s.pos.le)
  have f := mul_le_mul_of_nonneg_right s.space (Nat.cast_nonneg (j/G))
  have g := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.div_mul_le_self j G)) s.pos.le
  push_cast at g ⊢
  linarith only [h,f,g]

theorem total : (labels.card : ℝ) ≤ 17*(ε*H) := by
  have h := s.positive
  have a := (Nat.cast_le (α := ℝ) |>.mpr (s.low H.toNat)).trans
    (s.side (by have := s.room; omega))
  rw [Int.toNat_of_nonneg h.le,filter_true_of_mem s.range] at a
  rwa [← Int.cast_natCast H.toNat,Int.toNat_of_nonneg h.le] at a

theorem ends {j : ℕ} (a : u ≤ j) :
    ((labels.filter (EndStrip H j)).card : ℝ) ≤ 34*(ε*j) := by
  have sub : labels.filter (EndStrip H j) ⊆ labels.filter (fun x => x < (j : ℤ)) ∪
      labels.filter (fun x => H-1-(j : ℤ) < x) := by
    intro x h
    obtain ⟨m,e|e⟩ := mem_filter.mp h
    · exact mem_union_left _ (mem_filter.mpr ⟨m,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨m,by omega⟩)
  have t := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (s.low j) (s.high j)))
  apply le_trans (Nat.cast_le.mpr t)
  rw [Nat.cast_add]
  exact (add_le_add (s.side a) (s.side a)).trans_eq (by ring)

#print axioms ends
end Spacing

end Cut.MixWeight
