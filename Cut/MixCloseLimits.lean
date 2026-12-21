import Cut.MixCloseWins

/-!
Scalar bounds before the selection is made. The number of
unplaced vertices and the exceptional layer size may be
replaced by any upper bounds. The index u is the last prefix
length for which we rely solely on opening offers.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open MixMenu (Rates)
open scoped Classical
noncomputable section

def late (Δ : ℕ) (ψ δ : ℝ) := min δ (midLimit Δ ψ)

theorem late_pos (Δ : ℕ) {ψ δ : ℝ} (p : 0 < ψ) (q : 0 < δ) :
    0 < late Δ ψ δ := lt_min q (midLimit_pos Δ p)

structure Limits (M S G K b u d Δ f l n : ℕ) (ψ δ ε : ℝ) : Prop where
  narrow : 10*S ≤ M
  lo : 20 ≤ u
  supply : u ≤ S/(200*K)
  space : 1 ≤ δ*G
  old : (b:ℝ)+1 ≤ δ*u
  err : ε ≤ δ*u
  pieces : (n:ℝ) ≤ δ*M
  small : 3 ≤ d
  pivot : (d:ℝ)+1 ≤ δ*M
  big : 100*(d*d+1) ≤ M
  large : 100*(Δ*Δ+1) ≤ M
  layers : (f:ℝ)+b+((Δ:ℝ)+1)*l ≤ late Δ ψ δ*M
  test : ε ≤ late Δ ψ δ*M

variable {T : Tree} {B F : Board T} {L U : Finset T.V} {path : Bool} {marked : Finset Asset}
  {M S G K b u d Δ f l n : ℕ} {ψ δ ε : ℝ}

theorem Limits.cut (q : Limits M S G K b u d Δ f l n ψ δ ε) : u ≤ S/10 := by
  have t := q.supply
  by_cases z : K = 0
  · rw [z,mul_zero,Nat.div_zero] at t
    omega
  exact t.trans (Nat.div_le_div_left (by omega) (by decide))

theorem Limits.le_limit (q : Limits M S G K b u d Δ f l n ψ δ ε) : u ≤ limit M := by
  have := q.cut
  have := q.narrow
  unfold limit
  omega

theorem Limits.late_bound (q : Limits M S G K b u d Δ f l n ψ δ ε) :
    (f:ℝ)+b+((Δ:ℝ)+1)*l ≤ δ*M :=
  q.layers.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))

theorem Limits.err_bound (q : Limits M S G K b u d Δ f l n ψ δ ε) :
    ε ≤ δ*M := q.test.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))

theorem Limits.layer_cap (q : Limits M S G K b u d Δ f l n ψ δ ε)
    (clean : Clean F B marked) (s : Sparse T F.P F.p M G b)
    (legal : Legal path M marked.toList) (size : (fixed T F.P F.p M).card ≤ f)
    (count : L.card ≤ l) : (layerCap B M Δ L marked:ℝ) ≤ late Δ ψ δ*M := by
  have le : layerCap B M Δ L marked ≤ f+b+(Δ+1)*l :=
    Nat.add_le_add ((B.midSpent_le _ _).trans ((clean.total legal s).trans
      (Nat.add_le_add_right size _))) (Nat.mul_le_mul_left _ count)
  apply le_trans (Nat.cast_le.mpr le)
  push_cast
  exact q.layers

theorem Limits.final_cap (q : Limits M S G K b u d Δ f l n ψ δ ε)
    (clean : Clean F B marked) (s : Sparse T F.P F.p M G b)
    (legal : Legal path M marked.toList) (size : (fixed T F.P F.p M).card ≤ f)
    (count : L.card ≤ l) (rest : U.card ≤ n)
    (miss : (missed B M (limit M):ℝ) ≤ 2*(δ*M)) :
    (finalCap B M Δ d L U marked:ℝ) ≤ 16*(δ*M) := by
  have le : (B.spent marked).card + (Δ+1)*L.card ≤ f+b+(Δ+1)*l :=
    Nat.add_le_add ((clean.total legal s).trans (Nat.add_le_add_right size _))
      (Nat.mul_le_mul_left _ count)
  have old := Nat.cast_le (α := ℝ) |>.mpr le
  have cnt := (Nat.cast_le.mpr rest).trans q.pieces
  unfold finalCap
  push_cast at old ⊢
  linarith only [q.late_bound,old,cnt,miss,q.pivot]

#print axioms Limits.final_cap
#print axioms Limits.layer_cap

end
end Cut.MixClose
