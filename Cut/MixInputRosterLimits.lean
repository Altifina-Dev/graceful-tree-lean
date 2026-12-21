import Cut.MixCloseLimits
import Mathlib.Data.Real.Archimedean

/-!
The common scale for the three openings. The reciprocal c controls
the spacing error and is chosen before the exceptional degree bound.
Only the reciprocal z for the final layer depends on that bound.
-/

namespace Cut.MixInput
open MixClose
noncomputable section

def rosterIndex (L S : ℕ) := S/(200*L)

def rosterFactor (L q : ℕ) := q*(400*L)

def rosterGrid (L c : ℕ) := 400*L*c

def rosterCost (Δ c z r : ℕ) := 12 + z*(r+1+(Δ+1)*r) + 4*c*(r+1)

def rosterOrder (d Δ c : ℕ) := 2*(100*(d*d+1)+100*(Δ*Δ+1)+c*(d+1))

structure RosterLimits (N M S G L b u d Δ n l a w q : ℕ) (ψ δ ε : ℝ) : Prop where
  limits : Limits M S G L b u d Δ n l 0 ψ δ 0
  cut : N ≤ q*u
  space : 1 ≤ ε*G
  burden : (b:ℝ)+16 ≤ ε*u
  outside : (a:ℝ) ≤ δ/2*M
  gap : (S:ℝ) ≤ ε*(M+1)
  spent : (n:ℝ)+w+1 ≤ ε*(M+1)

variable {N M S G L b d Δ n l a w q c z h r t : ℕ} {ψ δ ε : ℝ}

theorem roster_reciprocal (p : 0 < ε) : ∃ c : ℕ, 0 < c ∧ 1 ≤ ε*c := by
  obtain ⟨c,hc⟩ := exists_nat_gt (1/ε)
  exact ⟨c,Nat.cast_pos.mp (lt_trans (by positivity) hc),
    by rw [mul_comm,← div_le_iff₀ p]; exact hc.le⟩

private theorem scale {x y : ℕ} (p : 0 < ε) (rate : 1 ≤ ε*c) (le : c*x ≤ y) :
    (x:ℝ) ≤ ε*y := by
  have cmp := mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg x)
  rw [one_mul,mul_assoc,← Nat.cast_mul] at cmp
  exact cmp.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) p.le)

theorem roster_index (cp : 0 < c) (lp : 0 < L)
    (sites : rosterGrid L c*(h+21) ≤ S)
    (cost : b ≤ h+S/rosterGrid L c+5) (wide : N ≤ q*S) :
    0 < S ∧ 20 ≤ rosterIndex L S ∧ rosterIndex L S ≤ S ∧
    c*(b+16) ≤ rosterIndex L S ∧ N ≤ rosterFactor L q * rosterIndex L S := by
  let u := rosterIndex L S
  have lp' : 0 < 200*L := by omega
  have fees : c*(b+16) ≤ u := by
    refine (Nat.le_div_iff_mul_le lp').mpr ?_
    have le := Nat.mul_le_mul_left (rosterGrid L c)
      (show b+16 ≤ (h+21) + S/rosterGrid L c by omega)
    rw [Nat.mul_add _ (h+21)] at le
    have pay := Nat.mul_div_le S (rosterGrid L c)
    have eq : rosterGrid L c*(b+16) = 2*(c*(b+16)*(200*L)) := by
      unfold rosterGrid
      ring
    omega
  have big : 20 ≤ u := by
    refine (Nat.le_div_iff_mul_le lp').mpr (le_trans ?_ sites)
    have cmp := Nat.mul_le_mul (show 1 ≤ c from cp) (show 20 ≤ h+21 by omega)
    have le := Nat.mul_le_mul_left (400*L) cmp
    unfold rosterGrid
    rw [Nat.mul_assoc]
    omega
  have small : u ≤ S := Nat.div_le_self _ _
  refine ⟨by omega,big,small,fees,wide.trans ?_⟩
  unfold rosterFactor
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have eq : S%(200*L) + (200*L)*u = S := Nat.mod_add_div S (200*L)
  have := Nat.mod_lt S lp'
  have := Nat.mul_le_mul_left (200*L) (show 1 ≤ u by omega)
  change S ≤ 400*L*u
  rw [show 400*L*u = 2*((200*L)*u) by ring]
  omega

private theorem margins (sz : N = M+S+1) (pos : 0 < S)
    (small : rosterCost Δ c z r*S ≤ N) :
    10*S ≤ M ∧ N ≤ 2*M ∧ z*(r+1+(Δ+1)*r)*S ≤ M ∧ 4*c*(r+1)*S ≤ M := by
  unfold rosterCost at small
  rw [Nat.add_mul,Nat.add_mul] at small
  omega

private theorem layer_size (near : n ≤ r*S) (extra : b ≤ S) (left : l ≤ r*S)
    (cap : z*(r+1+(Δ+1)*r)*S ≤ M) :
    z*(n+b+(Δ+1)*l) ≤ M := by
  rw [Nat.mul_assoc] at cap
  refine le_trans (Nat.mul_le_mul_left z ?_) cap
  rw [Nat.add_mul (r+1),Nat.add_mul r,one_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.add_le_add near extra) (Nat.mul_le_mul_left _ left)

private theorem loss_size (pos : 0 < S) (near : n ≤ r*S) (lost : a ≤ r*S+t)
    (cost : w ≤ r*S+t) (cap : 4*c*(r+1)*S ≤ M) (tiny : 4*c*t ≤ M) :
    c*(2*a) ≤ M ∧ c*S ≤ M ∧ c*(n+w+1) ≤ M+1 := by
  have f := Nat.mul_le_mul_left c lost
  have g := Nat.mul_le_mul_left c cost
  have h := Nat.mul_le_mul_left c near
  have i := Nat.mul_le_mul_left c (show 1 ≤ S from pos)
  rw [Nat.mul_add] at f g
  rw [show 4*c*(r+1)*S = 4*(c*(r*S)+c*S) by ring] at cap
  rw [Nat.mul_assoc] at tiny
  rw [Nat.mul_left_comm c 2,Nat.mul_add,Nat.mul_add]
  omega

theorem roster_limits (p : 0 < ε) (le : ε ≤ δ) (pay : 0 < ψ)
    (cp : 0 < c) (rate : 1 ≤ ε*c) (cash : 1 ≤ late Δ ψ δ*z)
    (lp : 0 < L) (space : c ≤ G) (d₀ : 3 ≤ d)
    (size : N = M+S+1) (big : rosterOrder d Δ c ≤ N)
    (small : rosterCost Δ c z r*S ≤ N) (wide : N ≤ q*S)
    (sites : rosterGrid L c*(h+21) ≤ S) (cost : b ≤ h+S/rosterGrid L c+5)
    (tiny : 8*c*t ≤ N) (near : n ≤ r*S) (left : l ≤ r*S)
    (lost : a ≤ r*S+t) (mass : w ≤ r*S+t) :
    RosterLimits N M S G L b (rosterIndex L S) d Δ n l a w (rosterFactor L q) ψ δ ε := by
  obtain ⟨pos,lo,cut,fees,short⟩ := roster_index cp lp sites cost wide
  obtain ⟨narrow,twice,cap,budget⟩ := margins size pos small
  have dp := p.trans_le le
  have lp' := late_pos Δ pay dp
  have charge : 4*c*t ≤ M := by
    rw [show 8*c*t = 2*(4*c*t) by ring] at tiny
    omega
  obtain ⟨half,gap,spent⟩ := loss_size pos near lost mass budget charge
  have extra : b ≤ S := by
    have := Nat.mul_le_mul_right (b+16) (show 1 ≤ c from cp)
    omega
  have layers := scale lp' cash (layer_size near extra left cap)
  have old := scale p rate fees
  have sp := rate.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr space) p.le)
  unfold rosterOrder at big
  have pivot := scale p rate (show c*(d+1) ≤ M by omega)
  have missing := scale p rate half
  have full := scale p rate (gap.trans (Nat.le_succ M))
  have edge := scale p rate spent
  push_cast at layers old pivot missing full edge
  have raise (x : ℕ) := mul_le_mul_of_nonneg_right le (Nat.cast_nonneg x)
  refine ⟨⟨narrow,lo,le_rfl,sp.trans (raise G),?_,by positivity,by simp [mul_nonneg dp.le],
      d₀,pivot.trans (raise M),by omega,by omega,layers,by positivity⟩,
    short,sp,old,?_,full,edge⟩
  · linarith only [old,raise (rosterIndex L S)]
  linarith only [missing,raise M]

#print axioms roster_limits

end
end Cut.MixInput
