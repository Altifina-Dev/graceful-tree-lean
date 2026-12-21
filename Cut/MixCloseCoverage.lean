import Cut.MixCloseLimits

/-!
The selected rows need only lower bounds on coverage. In the
two prefixes the tests begin at the cutoff u. For shorter
prefixes monotonicity of the number of gaps suffices.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open MixMark.Library (prefixMean)
open scoped Classical
noncomputable section

variable {T : Tree}

structure Coverage (B : Board T) (path : Bool) (W : Finset (Window T))
    (M u : ℕ) (D : MixWeight.Reserve path) (δ : ℝ) : Prop where
  volume : D.total ≤ (W.card:ℝ) + δ*M
  paid : ∀ j, u ≤ j → j ≤ limit M → (j:ℝ) ≤ (firstPaid B M j).card + 2*(δ*j)
  heads : ∀ j, u ≤ j → j < limit M →
    prefixMean path D j ≤ (firstHeads B path W j).card + 2*(δ*j)

variable {B F : Board T} {path : Bool} {W : Finset (Window T)} {D : MixWeight.Reserve path}
  {marked : Finset Asset} {M S X G K b u d Δ f l n : ℕ} {ψ δ ε : ℝ}

theorem Coverage.miss (a : Coverage B path W M u D δ) (j : ℕ)
    (lo : u ≤ j) (hi : j ≤ limit M) : (missed B M j:ℝ) ≤ 2*(δ*j) := by
  have eq := congrArg (Nat.cast : ℕ → ℝ) (missed_count B M j)
  push_cast at eq
  linarith only [eq,a.paid j lo hi]

theorem Coverage.total_miss (a : Coverage B path W M u D δ) (q : Limits M S G K b u d Δ f l n ψ δ ε)
    (pos : 0 < δ) : (missed B M (limit M):ℝ) ≤ 2*(δ*M) :=
  (a.miss _ q.le_limit le_rfl).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le ..)) pos.le) (by norm_num))

theorem Coverage.absent (a : Coverage B path W M u D δ) (h : B.Sound X S M)
    (p : Pending B path W) (marks : anchors B path W ⊆ marked)
    (j : ℕ) (lo : u ≤ j) (hi : j < limit M)
    (estimate : ((marked.filter (lowHead path j)).card:ℝ) ≤ prefixMean path D j + δ*j) :
    ((absentHeads B path W j marked).card:ℝ) ≤ 3*(δ*j) := by
  have eq := congrArg (Nat.cast : ℕ → ℝ) (p.count_heads h marks j)
  push_cast at eq
  linarith only [eq,a.heads j lo hi,estimate]

theorem Limits.strips (q : Limits M S G K b u d Δ f l n ψ δ ε)
    (pos : 0 < δ) (j : ℕ) (lo : u ≤ j) :
    ((3*b + 32*(j/G+1):ℕ):ℝ) ≤ 67*(δ*j) := by
  have old := q.old.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lo) pos.le)
  have simple := mul_le_mul_of_nonneg_left q.space (Nat.cast_nonneg (j/G))
  have gap := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.div_mul_le_self j G)) pos.le
  push_cast at gap ⊢
  linarith only [old,simple,gap,Nat.cast_nonneg (α := ℝ) b]

theorem Coverage.block (a : Coverage B path W M u D δ)
    (q : Limits M S G K b u d Δ f l n ψ δ ε)
    (pos : 0 < δ) (h : B.Sound X S M) (p : Pending B path W)
    (clean : Clean F B marked) (s : Sparse T F.P F.p M G b)
    (legal : Legal path M marked.toList) (marks : anchors B path W ⊆ marked)
    (est : ∀ j ≤ M, |((marked.filter (lowHead path j)).card:ℝ) - prefixMean path D j| ≤ ε)
    (j : ℕ) (lo : u ≤ j) (hi : j < limit M) :
    ((blocked B path W M j marked).card:ℝ) ≤ 70*(δ*j) := by
  have err := q.err.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lo) pos.le)
  have v := (abs_le.mp (est _ (hi.le.trans (Nat.sub_le ..)))).2
  have loss := a.absent h p marks j lo hi (by linarith only [err,v])
  apply le_trans (Nat.cast_le.mpr (clean.blocked legal s W j))
  rw [Nat.cast_add]
  linarith only [loss,q.strips pos j lo]

#print axioms Coverage.block
#print axioms Coverage.total_miss

end
end Cut.MixClose
