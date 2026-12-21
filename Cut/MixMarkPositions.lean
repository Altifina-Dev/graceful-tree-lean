import Cut.MixMarkSteps

/-!
For a label there is one ordinary request. The anchor at the same
coordinate also uses it, and on a path so does the anchor one gap
away. The sum of the three contributions is exactly the position loss.
-/

namespace Cut.MixMark
open MixRepair MixWeight Finset
open scoped Classical
noncomputable section

variable {path : Bool} {M K : ℤ} {D : Reserve path} {r : ℕ}

theorem head_projection (same : path → ∀ u ∈ D.ordinary ++ D.packet, u.b-u.a = gap M) (j : ℤ) :
    D.mark j = D.rows (rowHits path (head path M j)) := by
  apply D.rows_congr
  intro u hu
  cases path with
  | false => simp [head,rowHits,Row.assets,MixMenu.hit,hit,eq_comm]
  | true =>
    have e : j = u.a ∧ j + gap M = u.b ↔ u.a = j := by have := same rfl u hu; omega
    simp [head,rowHits,Row.assets,MixMenu.hit,hit,e]

theorem add_rows (f g : Row → ℝ) :
    D.rows (fun u => f u + g u) = D.rows f + D.rows g := by
  have add (l : List Row) : (l.map (fun u => f u + g u)).sum =
      (l.map f).sum + (l.map g).sum := by
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  simp only [Reserve.rows,add]
  ring

theorem label_projection (same : path → ∀ u ∈ D.ordinary ++ D.packet, u.b-u.a = gap M)
    (j : ℤ) : Windows.labelLoss D j = D.rows (rowHits path (.label j)) +
      D.mark j + (if path then D.mark (j-gap M) else 0) := by
  unfold Windows.labelLoss
  rw [interchange]
  cases path with
  | false =>
    simp only [Bool.false_eq_true,if_false,add_zero,Reserve.mark,← add_rows]
    apply D.rows_congr
    intro u _
    change (∑ i : Fin 2, hit j (tuple false u i)) = _
    rw [show (univ : Finset (Fin 2)) = {0,1} by decide,sum_insert (by decide),sum_singleton]
    simp [tuple,rowHits,Row.assets,MixMenu.hit,hit,eq_comm,add_comm]
  | true =>
    simp only [if_true,Reserve.mark,← add_rows]
    apply D.rows_congr
    intro u hu
    change (∑ i : Fin 4, hit j (tuple true u i)) = _
    have e : u.a = j - gap M ↔ u.b = j := by have := same rfl u hu; omega
    rw [show (univ : Finset (Fin 4)) = {0,1,2,3} by decide,sum_insert (by decide),
      sum_insert (by decide),sum_insert (by decide),sum_singleton]
    simp [tuple,rowHits,Row.assets,MixMenu.hit,hit,e,
      show j = u.x ↔ u.x = j from eq_comm,show j = u.y ↔ u.y = j from eq_comm]
    ring

#print axioms label_projection

end
end Cut.MixMark
