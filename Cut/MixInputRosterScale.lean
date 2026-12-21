import Cut.MixInputRosterPortion

/-!
Two order thresholds used by every finite application.
The site threshold precedes the component bound. The threshold
on the full order may depend on that bound.
-/

namespace Cut.MixInput
open MixSupply MixClose MixOpen Finset
open scoped Classical
noncomputable section

def needSites (a L c t : ℕ) := 2*siteRate a L c + t

def needSize (a L c d Δ m : ℕ) :=
  3*a*L + 42*siteRate a L c + rosterOrder d Δ c + 2*m

def supplierGap (L c : ℕ) := 100000*L + rosterGrid L c

def interior (N S : ℕ) := N-1-S

structure RosterScale (N h L G d Δ c z r a t m : ℕ) : Prop where
  band : RosterBand N a L
  grid : 1024 ≤ L
  even : 2 ∣ L
  space : c ≤ G
  cp : 0 < c
  pivot : 3 ≤ d
  cheap : rosterCost Δ c z r ≤ a
  order : rosterOrder d Δ c ≤ N
  big : 2*m ≤ N
  sites : t*h ≤ N
  small : rosterGrid L c*(h+21) ≤ rowSize N a L
  reserve : 100000*L^3*(h+1) ≤ rowSize N a L

variable {N h L G d Δ c z r a t m S B Z k : ℕ}

theorem roster_scale (grid : 1024 ≤ L) (even : 2 ∣ L) (space : c ≤ G)
    (cp : 0 < c) (pivot : 3 ≤ d) (cheap : rosterCost Δ c z r ≤ a)
    (order : needSize a L c d Δ m ≤ N) (sites : needSites a L c t*h ≤ N) :
    RosterScale N h L G d Δ c z r a t m := by
  unfold needSize at order
  have large : 12 ≤ a := by unfold rosterCost at cheap; omega
  have v := roster_band (a := a) (L := L) (N := N) (by omega) (by omega) (by omega)
  obtain ⟨small,reserve⟩ := v.sites (Nat.le_add_right _ _) (by omega) sites
  exact ⟨v,grid,even,space,cp,pivot,cheap,by omega,by omega,
    (Nat.mul_le_mul_right h (Nat.le_add_left _ _)).trans sites,small,reserve⟩

namespace RosterScale
variable (v : RosterScale N h L G d Δ c z r a t m)
include v

theorem lower : 12 ≤ a := by
  have := v.cheap
  unfold rosterCost at this
  omega

theorem length (u : rowSize N a L ≤ S) (w : S ≤ 3*rowSize N a L) :
    N = interior N S+S+1 ∧ m ≤ interior N S := by
  obtain ⟨size,_,high⟩ := v.band.length v.lower u w
  exact ⟨size,by unfold interior; have := v.big; omega⟩

theorem portion (bp : 0 < B) (large : B*Z ≤ a) (w : S ≤ 3*rowSize N a L) :
    Z*S ≤ N/B :=
  portion_room bp large ((Nat.mul_le_mul_left _ w).trans v.band.small)

theorem input {ψ δ ε : ℝ} (p : 0 < ε) (le : ε ≤ δ) (pay : 0 < ψ)
    (rate : 1 ≤ ε*c) (cash : 1 ≤ late Δ ψ δ*z)
    (u : rowSize N a L ≤ S) (w : S ≤ 3*rowSize N a L) :
    RosterInput N (interior N S) S G L d Δ h (6*a) c z r ψ δ ε :=
  v.band.input p le pay v.cp rate cash v.space v.pivot v.order v.cheap v.small
    u w (v.length u w).1

theorem track :
    100*L^3*h ≤ L*rowCount N a L ∧ 21*(L*rowCount N a L) < N-1 :=
  v.band.track v.lower v.reserve

theorem short : h ≤ rowSize N a L := by
  have p : 0 < rosterGrid L c := by
    have := v.band.grid
    have := v.cp
    unfold rosterGrid
    positivity
  exact (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_left _ p).trans v.small)

end RosterScale

theorem RosterScale.supplier {V : Type*} {H : Finset V}
    (v : RosterScale N H.card L G d Δ c z r a t m) (slow : 60*supplierGap L c*L^3 ≤ k) :
    Room H L (rowSize N a L) (interior N (rowSize N a L)) (supplierGap L c) k :=
  v.band.supplier v.grid v.even (Nat.le_add_right _ _) slow v.lower v.reserve
    (v.length le_rfl (by omega)).1

#print axioms roster_scale
#print axioms RosterScale.supplier
#print axioms RosterScale.input
#print axioms RosterScale.portion

end
end Cut.MixInput
