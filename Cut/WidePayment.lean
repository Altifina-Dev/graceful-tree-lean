import Cut.WidePrescribed
import Cut.WideLayout
import Cut.JoinStemSelection

/-!
Recompute payments from the rank steps at the actual order.
Together with the two free covers this gives all the opening data
and the bound on occupied positions needed for counting.
-/

namespace Cut.Join.Grid.Initial.Placement

open List G57

variable {m K J B E h g M W Q G N A : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g M} (d : I.Placement W Q)
    (size : I.n₁ + 2*A*(2*I.k-1) + (I.n₂ + 2*0*(2*I.k-1)) = N+1)

theorem resized_payments :
    (((I.short.flatMap d.paths ++ oldEdges d.stems d.auxiliary d.connections [] d.records).map
      (I.u.changeEdge size)).map gap).Perm
      ((d.used false).paid N false ++ (d.used true).paid N true) := by
  rw [d.steps_eq,I.u.relabel_steps size _ d.legal_steps,perm_iff_count]
  intro z
  have hh : ∀ e ∈ d.steps, Legal (I.u.resize size) e := by
    intro e he
    have old := d.legal_steps e he
    exact ⟨old.start,old.finish,old.same,old.exception⟩
  simp only [Used.paid,used,count_append]
  generalize d.steps = es at *
  induction es with
  | nil => simp [drawSteps]
  | cons e es ih =>
    obtain ⟨he,h⟩ := forall_mem_cons.mp hh
    specialize ih h
    unfold drawSteps at *
    cases hs : e.1.side <;> simp [count_cons,legal_gap he,hs,-map_map] at ih ⊢ <;> omega

include size in
theorem wide_admits {ps qs : List Exchange.Path}
    (ho : Fills I.u false (128*G*h) (d.used false) ps)
    (hi : Fills I.u true (128*G*h) (d.used true) qs)
    (fit : Scale.Fits G B m N h) (large : 10^7 ≤ G)
    (small : I.n₁ + I.n₂ ≤ 12000*(h*(h+B*m))) :
    WideAdmits L p 2 (128*G) K N h I.k I.d (12000*(h*(h+B*m))) := by
  have hh := d.parameters.bands.large_height
  obtain ⟨bound,free,lower⟩ := scale_bounds fit large (by omega) I.lower I.upper
  rw [Nat.mul_assoc 4] at free
  exact I.u.wide_of_resize size (d.prescribed (by omega)) ho hi
    (d.resized_payments size) I.pieces bound (by omega) small

#print axioms resized_payments
#print axioms wide_admits

end Cut.Join.Grid.Initial.Placement
