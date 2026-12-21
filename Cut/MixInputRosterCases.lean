import Cut.MixInputRosterLimits
import Cut.MixOpenPathRegular

/-!
Applying the same cutoff to a track opening, a copy opening,
or a path opening. Count local labels by all placed vertices.
The term independent of S accounts for the parity component
or, in the path case, the core contacts and separator.
-/

namespace Cut.MixInput
open MixSupply MixClose MixOpen Finset
open scoped Classical
noncomputable section

def forestRate (Δ : ℕ) := 3*(Δ+1)^3+3

def copyRate (k : ℕ) := k*(k+1)+3

structure RosterInput (N M S G L d Δ h q c z r : ℕ) (ψ δ ε : ℝ) : Prop where
  pos : 0 < ε
  le : ε ≤ δ
  pay : 0 < ψ
  cp : 0 < c
  rate : 1 ≤ ε*c
  cash : 1 ≤ late Δ ψ δ*z
  lp : 0 < L
  space : c ≤ G
  pivot : 3 ≤ d
  size : N = M+S+1
  big : rosterOrder d Δ c ≤ N
  small : rosterCost Δ c z r*S ≤ N
  wide : N ≤ q*S
  sites : rosterGrid L c*(h+21) ≤ S

variable {N M S G L b d Δ n l a w q c z h r t K k D j u : ℕ} {ψ δ ε : ℝ}

namespace RosterInput

theorem room (v : RosterInput N M S G L d Δ h q c z r ψ δ ε) : h+21 ≤ S := by
  have gp : 0 < rosterGrid L c := by
    have := v.lp
    have := v.cp
    unfold rosterGrid
    positivity
  exact (Nat.le_mul_of_pos_left _ gp).trans v.sites

theorem limits (v : RosterInput N M S G L d Δ h q c z r ψ δ ε)
    (cost : b ≤ h+S/rosterGrid L c+5) (tiny : 8*c*t ≤ N)
    (near : n ≤ r*S) (left : l ≤ r*S) (lost : a ≤ r*S+t) (mass : w ≤ r*S+t) :
    RosterLimits N M S G L b (rosterIndex L S) d Δ n l a w (rosterFactor L q) ψ δ ε :=
  roster_limits v.pos v.le v.pay v.cp v.rate v.cash v.lp v.space v.pivot v.size v.big
    v.small v.wide v.sites cost tiny near left lost mass

theorem forest (v : RosterInput N M S G L d Δ h q c z (forestRate Δ) ψ δ ε)
    (tiny : 8*c*(K+K*K) ≤ N) (placed : n ≤ h+2*S)
    (fringe : a ≤ 3*S*(Δ+1)^2) (layer : l ≤ a) :
    RosterLimits N M S G L h (rosterIndex L S) d Δ n l
      (a+K) (a*Δ+K*K) (rosterFactor L q) ψ δ ε := by
  have case₁ := Nat.mul_le_mul_right (Δ+1) fringe
  have eq : 3*S*(Δ+1)^2*(Δ+1) = 3*(Δ+1)^3*S := by ring
  rw [eq,Nat.mul_add,mul_one] at case₁
  have spread : forestRate Δ*S = 3*(Δ+1)^3*S + 3*S := Nat.add_mul _ _ _
  have small := v.room
  exact v.limits ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) tiny
    (by omega) (by omega) (by omega) (by omega)

private theorem bill {V : Type*} (H : Finset V) (cp : 0 < c) (lp : 0 < L)
    (wide : rosterGrid L c ≤ D) : error D S H ≤ H.card+S/rosterGrid L c+5 := by
  have gp : 0 < rosterGrid L c := by unfold rosterGrid; positivity
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_left wide gp) _) _

theorem copies {V : Type*} {H : Finset V}
    (v : RosterInput N M S L L d 0 H.card q c z (copyRate k) ψ δ ε)
    (wide : rosterGrid L c ≤ D) (tiny : 8*c*(K+K*K) ≤ N)
    (placed : n ≤ H.card+S*k) :
    RosterLimits N M S L L (error D S H) (rosterIndex L S) d 0 n 0
      (S*k+K) (S*k*(k+1)+K*K) (rosterFactor L q) ψ δ ε := by
  have spread : copyRate k*S = S*k*(k+1) + 3*S := by unfold copyRate; ring
  have le : S*k ≤ S*k*(k+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  have := v.room
  exact v.limits (bill H v.cp v.lp wide) tiny (by omega) (Nat.zero_le _) (by omega) (by omega)

theorem paths {V : Type*} {H : Finset V}
    (v : RosterInput N M S L L d 0 H.card q c z 100 ψ δ ε)
    (wide : rosterGrid L c ≤ D) (tiny : 16*c*(1+t+N/(K+1)) ≤ N)
    (placed : n ≤ H.card+j+S) (fringe : j ≤ 18*(extent L S+1)) :
    let a := j+t+N/(K+1)+1
    RosterLimits N M S L L (error D S H) (rosterIndex L S) d 0 n 0
      a (a*2) (rosterFactor L q) ψ δ ε := by
  intro a
  have cmp : extent L S ≤ S := Nat.div_le_self _ _
  have small := v.room
  have twice : 8*c*(2*(1+t+N/(K+1))) ≤ N := by
    rw [show 8*c*(2*(1+t+N/(K+1))) = 16*c*(1+t+N/(K+1)) by ring]
    exact tiny
  unfold a
  exact v.limits (bill H v.cp v.lp wide) twice (by omega) (Nat.zero_le _) (by omega) (by omega)

end RosterInput

variable {T : Tree} {P m : Finset T.V} {p : T.V → ℤ}

theorem fixed_le : (fixed T P p M).card ≤ P.card := (card_filter_le _ _).trans card_image_le

theorem RosterLimits.omitted
    (v : RosterLimits T.size M S G L b u d Δ P.card l a w q ψ δ ε)
    (loss : Loss T P m a w) :
    (((P ∪ m)ᶜ).card:ℝ) ≤ δ/2*M := (Nat.cast_le.mpr loss.count).trans v.outside

#print axioms RosterInput.forest
#print axioms RosterInput.copies
#print axioms RosterInput.paths
#print axioms RosterLimits.omitted

end
end Cut.MixInput
