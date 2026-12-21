import Cut.WidthOuter

/-!
Tolerance and quadratic charge of the resting ends. In the initial
range their number is controlled by the running rank. In the final
range it is controlled by the last possible starting rank of a rest.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening.Prepare

variable {m K J B E h g N W Q t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    (d : I.Placement W Q)
variable {n R b : ℕ}


variable {ρ : ℕ}

theorem small_charge {w M : ℕ}
    (hn : 1 ≤ n) (hw : 100000*n*n ≤ w)
    (hm : 5 ≤ M) (ratio : t ≤ M*w) (small : 1600*(n*n)*M*ρ ≤ w) :
    8*ρ ≤ Schedule.tol w n ∧ 100*(t*ρ) ≤ w/(2*n)*(w/(2*n)) := by
  constructor
  · rw [Schedule.tol,Schedule.unit,Nat.le_div_iff_mul_le (by decide),
      Nat.le_div_iff_mul_le (by positivity)]
    linarith only [small,Nat.mul_le_mul_right (n*n*ρ) hm]
  · have half : w ≤ 4*n*(w/(2*n)) := by
      have hh := Nat.lt_mul_div_succ w (show 0 < 2*n by positivity)
      linarith only [hh,hw,Nat.le_mul_of_pos_right n hn,Nat.zero_le n]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*(n*n) by positivity)
    linarith only [Nat.mul_self_le_mul_self half,Nat.mul_le_mul_right (1600*(n*n)*ρ) ratio,
      Nat.mul_le_mul_right w small]

variable (c : Conditions J B h W Q n R) (big : 10000000000000000*(B*B)*(n*n) ≤ h)
    (hb : 100000000*h ≤ b)
include c big hb

theorem outer_charge_late (low : I.top ≤ t) (high : t ≤ I.finalRank false)
    (bound : (b+1)*ρ ≤ 4*upper h B m) :
    let w := ht d false t
    8*ρ ≤ Schedule.tol w n ∧ 100*(t*ρ) ≤ w/(2*n)*(w/(2*n)) := by
  have hh := d.parameters.bands.large_height
  have hk := outer_late_many d low high c
  have ht₀ : (beginAt I false).t ≤ t := by
    rw [(outer_first I).1]
    change h*h+h+2+I.shift+32*(B*B)*m ≤ t at low
    omega
  obtain ⟨_,many,_,ratio⟩ := width_size d c false ht₀ high
  refine small_charge c.pos (by omega) (M := 262*h) (by omega) ratio ?_
  have h₁ : 100000000*h*ρ ≤ 4*upper h B m :=
    (Nat.mul_le_mul_right ρ (hb.trans (Nat.le_add_right _ _))).trans bound
  linarith only [Nat.mul_le_mul_left (n*n) h₁,reserve_upper (m := m) c big,I.lower,hk,
    Nat.zero_le (ht d false t)]

theorem outer_charge_early (low : 2*(h*h) ≤ t) (high : t ≤ I.top)
    (bound : (b+1)*ρ ≤ 4*t) :
    let w := ht d false t
    8*ρ ≤ Schedule.tol w n ∧ 100*(t*ρ) ≤ w/(2*n)*(w/(2*n)) := by
  have hB : 0 < B := by
    have := d.parameters.bands.large
    have := d.parameters.bands.large_unit
    omega
  have ratio := (high_outer d c low high).1
  have many := (early_size d c (show h*h ≤ t by omega) high).2.1
  refine small_charge c.pos (by have := c.room; omega) (M := 16384*B) (by omega) ratio ?_
  have h₁ : 100000000*h*ρ ≤ 4*t :=
    (Nat.mul_le_mul_right ρ (hb.trans (Nat.le_add_right _ _))).trans bound
  apply Nat.le_of_mul_le_mul_left _ hB
  linarith only [h₁,ratio,Nat.mul_le_mul_right ρ big,Nat.zero_le (B*ht d false t)]

theorem outer_reserved (_low : h*h ≤ t) (high : t ≤ I.finalRank false)
    (rank : (b+1)*ρ ≤ 4*t) (bound : (b+1)*ρ ≤ 4*upper h B m)
    (start : t < 2*(h*h) → ρ = 0) :
    let w := ht d false t
    8*ρ ≤ Schedule.tol w n ∧ 100*(t*ρ) ≤ w/(2*n)*(w/(2*n)) := by
  by_cases late : I.top ≤ t
  · exact outer_charge_late d c big hb late high bound
  by_cases early : t < 2*(h*h)
  · simp [start early]
  exact outer_charge_early d c big hb (by omega) (by omega) rank

theorem outer_terminal (bound : (b+1)*ρ ≤ 4*upper h B m) :
    let F := I.finalRank false
    let w := ht d false F
    8*ρ ≤ Schedule.tol w n ∧ 100*(F*ρ) ≤ w/(2*n)*(w/(2*n)) :=
  outer_charge_late d c big hb (outer_depth d).2 le_rfl bound

#print axioms outer_reserved
#print axioms outer_terminal

end Cut.Join.Grid.Width
