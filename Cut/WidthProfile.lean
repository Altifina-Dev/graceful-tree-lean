import Cut.WidthRatio
import Cut.JoinStemInventory

/-!
The scalar width hypothesis for the schedule, specialized to the
actual point and payment lists of the two openings.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening.Prepare

variable {m K J B E h g N W Q t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    (d : I.Placement W Q)
variable {n R b : ℕ}


theorem pool_eq (b : Bool) : d.book false b = pool d b := by
  rw [Initial.Placement.book]
  change d.trunk false b ++ d.lastEntries false b ++ [] = _
  rw [List.append_nil]
  rfl

theorem speed_bound {D w : ℕ} {a : ℤ} (pos : 1 ≤ D)
    (low : a ≤ ↑(200*D:ℕ)) (high : 401*Schedule.speed n*D ≤ w) :
    (Schedule.speed n:ℤ)*(2*a+1) ≤ w := by
  have ha : 2*a+1 ≤ ↑(401*D:ℕ) := by omega
  apply le_trans (mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg (Schedule.speed n)))
  exact_mod_cast (show Schedule.speed n*(401*D) ≤ w by linarith only [high])

variable (c : Conditions J B h W Q n R)
include c

theorem early_speed (low : h*h ≤ t) (high : t ≤ I.top)
    (nd : ((d.used false).x ++ (d.used false).y).Nodup)
    (sums : ((d.used false).edges.map Opening.Edge.payment).Nodup) :
    (Schedule.speed n:ℤ)*(2*Schedule.discrepancy (d.used false).x (d.used false).y
      (d.used false).edges t+1) ≤ ht d false t := by
  have hv := (d.positions false).subset
  have hp := (d.payments false).subset
  rw [pool_eq] at hv hp
  have dis := ready_counts_early d high nd sums hv hp
  rw [Nat.mul_assoc 200] at dis
  have hq : 0 < Q := by have := d.parameters.enough; omega
  apply speed_bound (Nat.mul_pos hq (show 0 < gauge I t from Nat.succ_pos _)) dis
  have hb : 0 < B := by
    have := d.parameters.bands.large_unit
    have := d.parameters.bands.large
    omega
  let w := ht d false t
  obtain ⟨_,many,step,_⟩ := early_size d c low high
  have small : B ≤ w := by have := c.height; omega
  have hg : B*gauge I t ≤ 4097*w := by
    apply Nat.le_of_mul_le_mul_left _ hb
    unfold gauge
    linarith only [Nat.mul_div_le (t-I.origin) (B*B),step,Nat.mul_le_mul_left B small]
  have hs := Nat.mul_le_mul_right (gauge I t) (tuning d c).2.1
  linarith only [hs,hg,Nat.zero_le w]

theorem late_speed (low : Late I s t) (high : t ≤ I.finalRank s)
    (nd : ((d.used s).x ++ (d.used s).y).Nodup) :
    (Schedule.speed n:ℤ)*(2*Schedule.discrepancy (d.used s).x (d.used s).y
      (d.used s).edges t+1) ≤ ht d s t := by
  have hm := d.parameters.size
  apply speed_bound (show 1 ≤ m by omega)
  · simpa using ready_counts d s t nd
  · linarith only [(late_size d c low high).2.1,(scarce d c).2.2,Nat.zero_le I.k]

theorem ready_width (s : Bool) (hb : 100000000*h ≤ b)
    (nd : ((d.used s).x ++ (d.used s).y).Nodup)
    (sums : ((d.used s).edges.map Opening.Edge.payment).Nodup)
    (t : ℕ) (low : (beginAt I s).t ≤ t) (high : t ≤ I.finalRank s) :
    let w := ht d s t
    0 ≤ square d s t ∧ 100000*n*n+2*R ≤ w ∧ 4*w ≤ t ∧
    80*t ≤ (b+1)*w ∧ (Schedule.speed n:ℤ)*
      (2*Schedule.discrepancy (d.used s).x (d.used s).y (d.used s).edges t+1) ≤ w := by
  obtain ⟨pos,many,dep,ratio⟩ := width_size d c s low high
  refine ⟨pos,many,dep,?_,?_⟩
  · linarith only [ratio,Nat.mul_le_mul_right (ht d s t) hb,Nat.zero_le (ht d s t),
      Nat.zero_le (h*ht d s t)]
  by_cases a : Late I s t
  · exact late_speed d c a high nd
  cases s
  · rw [(outer_first I).1] at low
    exact early_speed d c low (Nat.le_of_not_ge a) nd sums
  · exact (a low).elim

#print axioms ready_width

end Cut.Join.Grid.Width
