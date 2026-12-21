import Cut.FineOpenRanks

/-!
The first half of the planted pairs are on the upper side and the
second half on the lower side. Each exceptional stem contributes
only its planted pair.
-/

namespace Cut.Join.Grid

open List G57

def signAt (d j : ℕ) : ℤ := if j < d/2 then -1 else 1

theorem signs_cancel (d : ℕ) (even : d%2 = 0) : ((range d).map (signAt d)).sum = 0 := by
  have hd : range d = range (d/2) ++ (range (d/2)).map (d/2 + ·) := by
    rw [← range_add,show d/2+d/2 = d by omega]
  rw [hd,map_append,sum_append,map_map]
  have low : (range (d/2)).map (signAt d) = (range (d/2)).map (fun _ => (-1:ℤ)) := by
    apply map_congr_left
    intro j hj
    exact if_pos (mem_range.mp hj)
  have high : (range (d/2)).map (signAt d ∘ (d/2 + ·)) =
      (range (d/2)).map (fun _ => (1:ℤ)) := by
    apply map_congr_left
    intro j _
    simp [signAt]
  rw [low,high]
  simp [map_const',sum_replicate]

namespace Initial

variable {N k n₁ n₂ A : ℕ} (u : Layout (2*k-1) N n₁ n₂ A 0)
    {m K J B E h g M : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    (I : Initial L p K J B E h g M)

theorem planted_balance (legal : ∀ i ∈ I.extras, Legal u (I.special i false,I.special i true)) :
    ((I.extras.map (I.planted u)).map fun e => if e.1 ≤ u.cut then (1:ℤ) else -1).sum = 0 := by
  have eq := (I.extras_range.map (signAt I.d)).sum_eq
  rw [map_map] at eq ⊢
  refine Eq.trans (congrArg List.sum ?_) (eq.trans (signs_cancel I.d I.inner.copies.even))
  apply map_congr_left
  intro i hi
  have sh : shade u.cut ((I.special i false).label u) = (I.exColor i).toNat :=
    shade_label (legal i hi).start
  simp only [Function.comp_def,planted,leg,signAt]
  unfold shade exColor at sh
  by_cases test : i.val < I.d/2 <;> simp [test] at sh ⊢ <;> exact sh

#print axioms planted_balance

end Initial
end Cut.Join.Grid
