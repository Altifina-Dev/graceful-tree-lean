
import Cut.MixCloseCoverage

/-!
The certificates monitor the total marks and the heads. A lower
bound on surviving windows gives their count to the needed
accuracy, since all their anchors are already in the mark set.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open MixMenu (Rates)
open scoped Classical
noncomputable section

def discrepancy (path : Bool) (w : ℕ) (marked : Finset Asset) :=
  max ((heads marked).card - w) (width path*w - marked.card)

def allowance (e gaps cap : ℕ) := 3*(e + gaps) + 2*cap

variable {T : Tree} {B : Board T} {path : Bool} {W : Finset (Window T)} {D : MixWeight.Reserve path}
  {marked : Finset Asset} {M S X r d e gaps cap : ℕ} {δ ε : ℝ} {c : Rates (MixMark.width r)}

theorem discrepancy_fits (h : B.Sound X S M) (p : Pending B path W)
    (marks : anchors B path W ⊆ marked) (volume : D.total ≤ (W.card:ℝ) + δ*M)
    (err : ε ≤ δ*M) (total : |(marked.card:ℝ) - (width path:ℝ)*D.total| ≤ ε)
    (short : |((heads marked).card:ℝ) - D.total| ≤ ε) :
    (discrepancy path W.card marked:ℝ) ≤ 7*(δ*M) := by
  have side := abs_le.mp short
  have nonneg := (abs_nonneg _).trans (short.trans err)
  have size := card_le_card (anchors_heads marks)
  rw [p.size h] at size
  have high : (W.card:ℝ) ≤ D.total + δ*M := by
    linarith only [side.2,err,Nat.cast_le (α := ℝ) |>.mpr size]
  have low := (abs_le.mp total).1
  rw [discrepancy,Nat.cast_max,max_le_iff]
  constructor
  · rw [Nat.cast_sub size]
    linarith only [volume,side.2,err,nonneg]
  by_cases le : marked.card ≤ width path * W.card
  · rw [Nat.cast_sub le,Nat.cast_mul]
    have w : (width path:ℝ) ≤ 6 := by cases path <;> norm_num [width,arity,steps]
    linarith only [mul_le_mul_of_nonneg_right w nonneg,low,err,
      mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (width path))]
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge le)]
  rw [Nat.cast_zero]
  positivity

theorem Accuracy.allowance (a : Accuracy c d δ) (miss : (gaps:ℝ) ≤ 2*(δ*M))
    (fit : (e:ℝ) ≤ 7*(δ*M)) (spent : (cap:ℝ) ≤ 16*(δ*M)) :
    (allowance e gaps cap:ℝ) ≤ MixMark.fraction r c.θ*M := by
  have pos := mul_nonneg a.pos.le (Nat.cast_nonneg M)
  unfold MixClose.allowance
  push_cast
  linarith only [pos,fit,miss,spent,mul_le_mul_of_nonneg_right a.edit (Nat.cast_nonneg M)]

theorem Accuracy.enough (a : Accuracy c d δ) (m : 0 < M)
    (linear : c.θ*M ≤ 6*D.total) (volume : D.total ≤ (W.card:ℝ) + δ*M)
    (miss : (gaps:ℝ) ≤ 2*(δ*M)) : gaps < W.card := by
  have cmp := mul_lt_mul_of_pos_right (a.begin.trans_le c.order) (Nat.cast_pos.mpr m)
  have positive := mul_pos a.pos (Nat.cast_pos.mpr m)
  exact Nat.cast_lt (α := ℝ) |>.mp (by linarith only [cmp,positive,linear,volume,miss])

#print axioms discrepancy_fits
#print axioms Accuracy.allowance
#print axioms Accuracy.enough

end
end Cut.MixClose
