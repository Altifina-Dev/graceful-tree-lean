import Cut.BalanceDepthStrip

/-! Fix the bin count from the ratio bound H, then set W = B h.
Only the minimum value of μ must absorb rounding of block counts. -/

namespace Cut.BalanceDepth
open ScaleHigh Reverse

def bins (H : ℕ) := 100000 * (H + 1)
def factor (L : ℕ) := 2 * (20 + 640*capacity L)
def B (L H : ℕ) := 2 * bins H * factor L
def threshold (L H : ℕ) := 20 + 10000*roundoff L (bins H)
def donorLimit (L H : ℕ) := 1280 * B L H * H + 8

variable {V : Type*} {C : Type*} {S : ℤ} {L H h j w μ W : ℕ}

theorem params (large : Large S) (bound : R S ≤ h) (lower : μ ≤ h)
    (upper : h ≤ H*μ) (late : threshold L H ≤ μ) :
    Params S L h (bins H) (factor L*h) μ (B L H*h) := by
  unfold threshold at late
  have min : 20 ≤ μ := le_trans (Nat.le_add_right _ _) late
  have pos : 0 < h := by omega
  have calcW : factor L*h = 40*h + 20*losses L h := by
    unfold factor losses
    ring
  have even : factor L*h % 2 = 0 := by omega
  have enough : 10000*h ≤ bins H*μ := by
    unfold bins
    rw [mul_assoc,add_mul,one_mul]
    omega
  refine ⟨large,?_,by unfold bins; omega,even,?_,?_,?_,enough,?_,min⟩
  · rw [B,mul_assoc]
  · omega
  · omega
  · omega
  · exact le_trans (Nat.le_add_left _ _) late

theorem cost_bound (upper : h ≤ H*μ) (late : 20 ≤ μ) :
    8*budget (B L H*h) μ ≤ donorLimit L H := by
  have d := budget_bound (W := B L H*h) late
  have g : B L H*h ≤ B L H*H*μ := by
    rw [mul_assoc (B L H) H μ]
    exact Nat.mul_le_mul_left _ upper
  apply Nat.le_of_mul_le_mul_right _ (show 0 < μ by omega)
  rw [donorLimit,add_mul,mul_assoc 8,mul_assoc (1280 * _),mul_assoc 1280]
  nlinarith only [d,g]

namespace Frame
variable [Fintype V] [DecidableEq C] {f : Frame V C} {P : ℕ}

theorem Good.weaken (u : f.Good S P) (hPL : P ≤ L) : f.Good S L :=
  ⟨fun c => (u.bounded c).trans hPL,u.unique,u.inside,u.known,u.valid,u.apart⟩

end Frame

#print axioms params
#print axioms cost_bound

end Cut.BalanceDepth
