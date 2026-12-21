import Cut.MixInputRosterCases
import Cut.MixInputRoster

/-!
Choose the length of one row before constructing the opening.
The scan can return any length between one and three such rows.
Every length in this interval admits the same cutoffs, including
the threshold used to choose sites.
-/

namespace Cut.MixInput
open MixSupply MixClose MixOpen Finset Filter
open scoped Classical
noncomputable section

def rowCount (N a L : ℕ) := N/(3*a*L)

def rowSize (N a L : ℕ) := L * rowCount N a L

def siteRate (a L c : ℕ) := 6*a * max (rosterGrid L c) (100000*L^3)

structure RosterBand (N a L : ℕ) : Prop where
  rate : 0 < a
  grid : 0 < L
  count : 0 < rowCount N a L
  small : a*(3*rowSize N a L) ≤ N
  wide : N ≤ 6*a*rowSize N a L

variable {N a L c t S h G d Δ z r M D k : ℕ} {ψ δ ε : ℝ}

theorem roster_band (ap : 0 < a) (lp : 0 < L) (big : 3*a*L ≤ N) : RosterBand N a L := by
  have pos : 0 < 3*a*L := by positivity
  have cp : 1 ≤ rowCount N a L := (Nat.le_div_iff_mul_le pos).mpr (by simpa using big)
  refine ⟨ap,lp,cp,?_,?_⟩
  · rw [show a*(3*rowSize N a L) = 3*a*L*rowCount N a L by unfold rowSize; ring]
    exact Nat.mul_div_le _ _
  rw [show 6*a*rowSize N a L = 2*(3*a*L*rowCount N a L) by unfold rowSize; ring]
  have low := Nat.mul_le_mul_left (3*a*L) cp
  have rem := Nat.mod_lt N pos
  have eq : N%(3*a*L) + (3*a*L)*rowCount N a L = N := Nat.mod_add_div N _
  omega

namespace RosterBand
variable (v : RosterBand N a L)
include v

theorem positive : 0 < rowSize N a L := Nat.mul_pos v.grid v.count

theorem room (u : rowSize N a L ≤ S) (w : S ≤ 3*rowSize N a L) :
    a*S ≤ N ∧ N ≤ 6*a*S :=
  ⟨(Nat.mul_le_mul_left _ w).trans v.small,v.wide.trans (Nat.mul_le_mul_left _ u)⟩

theorem sites (low : 2*siteRate a L c ≤ t) (big : 42*siteRate a L c ≤ N)
    (tiny : t*h ≤ N) :
    rosterGrid L c*(h+21) ≤ rowSize N a L ∧ 100000*L^3*(h+1) ≤ rowSize N a L := by
  have share := (Nat.mul_le_mul_right h low).trans tiny
  have le : siteRate a L c*(h+21) ≤ N := by
    rw [Nat.mul_add,Nat.mul_comm _ 21]
    rw [Nat.mul_assoc] at share
    omega
  have cmp := le.trans v.wide
  unfold siteRate at cmp
  rw [Nat.mul_assoc] at cmp
  have cap := Nat.le_of_mul_le_mul_left cmp (show 0 < 6*a from Nat.mul_pos (by decide) v.rate)
  exact ⟨(Nat.mul_le_mul_right _ (le_max_left _ _)).trans cap,
    (Nat.mul_le_mul (le_max_right _ _) (by omega : h+1 ≤ h+21)).trans cap⟩

theorem length (cheap : 12 ≤ a) (u : rowSize N a L ≤ S) (w : S ≤ 3*rowSize N a L) :
    N = N-1-S+S+1 ∧ 10*S ≤ N-1-S ∧ N ≤ 2*(N-1-S) := by
  have le := (Nat.mul_le_mul_right S cheap).trans (v.room u w).1
  have := v.positive
  omega

theorem input (p : 0 < ε) (le : ε ≤ δ) (pay : 0 < ψ)
    (cp : 0 < c) (rate : 1 ≤ ε*c) (cash : 1 ≤ late Δ ψ δ*z)
    (space : c ≤ G) (pivot : 3 ≤ d) (big : rosterOrder d Δ c ≤ N)
    (cheap : rosterCost Δ c z r ≤ a)
    (sites : rosterGrid L c*(h+21) ≤ rowSize N a L)
    (u : rowSize N a L ≤ S) (w : S ≤ 3*rowSize N a L) (size : N = M+S+1) :
    RosterInput N M S G L d Δ h (6*a) c z r ψ δ ε := by
  obtain ⟨small,wide⟩ := v.room u w
  exact ⟨p,le,pay,cp,rate,cash,v.grid,space,pivot,size,big,
    (Nat.mul_le_mul_right _ cheap).trans small,wide,sites.trans u⟩

theorem supplier {V : Type*} {H : Finset V} (large : 1024 ≤ L)
    (even : 2 ∣ L) (grow : 100000*L ≤ D) (slow : 60*D*L^3 ≤ k)
    (cheap : 12 ≤ a) (sites : 100000*L^3*(H.card+1) ≤ rowSize N a L)
    (size : N = M+rowSize N a L+1) :
    Room H L (rowSize N a L) M D k := by
  have cmp := (Nat.mul_le_mul_right (rowSize N a L) cheap).trans
    (v.room le_rfl (show rowSize N a L ≤ 3*rowSize N a L by omega)).1
  have := v.positive
  exact ⟨large,even,grow,by omega,slow,sites⟩

theorem track (cheap : 12 ≤ a) (tiny : 100000*L^3*(h+1) ≤ rowSize N a L) :
    100*L^3*h ≤ L*rowCount N a L ∧ 21*(L*rowCount N a L) < N-1 := by
  have small := (Nat.mul_le_mul_right _ cheap).trans v.small
  have pos := v.positive
  change _ ≤ rowSize N a L ∧ 21*rowSize N a L < N-1
  exact ⟨(Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 100 ≤ 100000))
    (Nat.le_succ h)).trans tiny,by omega⟩

end RosterBand

theorem path_slack (separate : 32*c ≤ k) (tiny : 32*c*(1+t) ≤ N) :
    16*c*(1+t+N/(k+1)) ≤ N := by
  have more := (Nat.mul_le_mul_right (N/(k+1)) (separate.trans (Nat.le_succ k))).trans
    (Nat.mul_div_le N (k+1))
  have eq : 2*(16*c*(1+t+N/(k+1))) = 32*c*(1+t)+32*c*(N/(k+1)) := by ring
  omega

#print axioms roster_band
#print axioms RosterBand.sites
#print axioms RosterBand.input
#print axioms RosterBand.supplier
#print axioms RosterBand.track
#print axioms path_slack

end
end Cut.MixInput

namespace Cut.MixSupply
open Filter Finset
open scoped Classical

variable {T : Family} {H : Sets T} {c k m : ℕ}

theorem Hubs.degree_div (h : Hubs T H) (g : Grows (orders T)) (mp : 0 < m) :
    ∀ᶠ i in U, ∀ y, y ∉ H i → (T i).G.degree y ≤ (T i).size/m := by
  refine (h.degree g m).mono ?_
  intro i low
  apply low
  have := Nat.mod_add_div (T i).size m
  have := Nat.mod_lt (T i).size mp
  rw [Nat.mul_add,mul_one]
  omega

theorem Paths.slack (h : Paths T) (g : Grows (orders T)) (separate : 32*c ≤ k) :
    ∀ᶠ i in U, 16*c*(1+(T i).contacts.card+(T i).size/(k+1)) ≤ (T i).size :=
  (((g.const 1).add h.contacts) (32*c)).mono fun _ low =>
    MixInput.path_slack separate low.le

#print axioms Hubs.degree_div
#print axioms Paths.slack

end Cut.MixSupply
