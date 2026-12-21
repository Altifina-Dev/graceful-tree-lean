import Cut.MixPlaceInstances
import Cut.MixInputRosterScale
import Cut.MixInputRoster
import Cut.MixOpenLeafRegular
import Cut.MixSupply

/-!
Preserve a fixed fraction of three separated sets. This fraction
is chosen before the opening, whereas the extent of the opening
can be made small after the maximum degree of its layers is known.
-/

namespace Cut.MixForest
open G57 MixSupply MixClose MixOpen MixPlace MixInput Slice Finset Filter
open scoped Classical
noncomputable section

variable {N S L D h p l j g a K d r z : ℕ}

theorem lanes (v : RosterBand N a L) (rate : 2*r ≤ a)
    (many : N ≤ r*p) (few : h ≤ rowSize N a L) : rowCount N a L + h ≤ p := by
  have cnt : rowCount N a L ≤ rowSize N a L := Nat.le_mul_of_pos_left _ v.grid
  have rp : 0 < r := by
    have := v.positive
    by_contra! no
    rw [show r = 0 by omega,zero_mul] at many
    have := (Nat.le_mul_of_pos_left _ v.rate).trans v.small
    omega
  apply Nat.le_of_mul_le_mul_left _ rp
  have t := (Nat.mul_le_mul_right (3*rowSize N a L) rate).trans (v.small.trans many)
  have k := Nat.mul_le_mul_left r (Nat.add_le_add cnt few)
  exact k.trans ((le_of_eq (by ring : r*(rowSize N a L + rowSize N a L) =
    2*r*rowSize N a L)).trans ((Nat.mul_le_mul_left _ (by omega)).trans t))

theorem budget (few : h ≤ S) (placed : p ≤ h+2*S) (layers : j ≤ 3*S*(D+1)^2) :
    p+j ≤ forestRate D*S := by
  have a : 3*S*(D+1)^2 ≤ 3*S*(D+1)^3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  rw [forestRate,show (3*(D+1)^3+3)*S = 3*S*(D+1)^3+3*S by ring]
  omega

theorem parity (room : a*S ≤ N) (high : p+j ≤ forestRate D*S)
    (rate : 2*d*forestRate D ≤ a) (pos : 0 < N) : d*(p+j) < N := by
  have m := (Nat.mul_le_mul_right S rate).trans room
  have n := Nat.mul_le_mul_left (2*d) high
  rw [← Nat.mul_assoc] at n
  rw [Nat.mul_assoc 2 d (p+j)] at n
  omega

variable {T : Tree} {H F P J U W : Finset T.V} {G c t m A : ℕ}

theorem enough (gp : 0 < g) (loss : Loss T P W (J.card+K) A)
    (high : P.card + J.card ≤ forestRate D*S)
    (pay : forestRate D*S ≤ T.size/g) (small : g*K ≤ T.size) :
    4*(T.size/g) + (Wᶜ).card ≤ 6*(T.size/g) := by
  have cmp : K ≤ T.size/g := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by rw [Nat.mul_comm]; exact small)
  have := lost_mobile loss
  omega

theorem bounds (v : RosterScale T.size H.card L G d D c z (forestRate D) a t m)
    (low : rowSize T.size a L ≤ S) (high : S ≤ 3*rowSize T.size a L)
    (small : 8*c*(K+K*K) ≤ T.size) (placed : P.card ≤ H.card+2*S)
    (fringe : J.card ≤ 3*S*(D+1)^2) :
    Bounds T.size (interior T.size S) S G L H.card (rosterIndex L S) d D P.card
      (J \ P).card (J.card+K) (J.card*D + K*K) (rosterFactor L (6*a)) c z :=
  fun _ _ _ p le pay rate cash =>
    (v.input p le pay rate cash low high).forest small placed fringe (card_le_card sdiff_subset)

#print axioms lanes
#print axioms bounds

end
end Cut.MixForest
