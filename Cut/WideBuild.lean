import Cut.WideParameters
import Cut.WidePayment
import Cut.IntervalFinal

/-!
Openings for a nonpath, with arbitrary fixed reciprocal scale G.
The fixed grid may use reservations. A larger grid uses direct
steps throughout and is charged by the logarithm of the order.
-/

namespace Cut.Join

open G57

universe u

theorem wide_build (G K : ℕ) (hG : 10^7 ≤ G) (hK : 1 ≤ K) :
    ∃ B₀ H M : ℕ, 0 < B₀ ∧
    ∀ {V : Type u} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
      (S : TreeSkeleton T) {m : ℕ} (e : Fin m ≃ S.chains.Chain),
      3 ≤ m → ∀ B h, B₀ ≤ B → H ≤ h →
      (B = B₀ ∨ M * B * (Nat.log 2 (Fintype.card V - 1) + 1) ≤ h) →
      Scale.Fits G B m (Fintype.card V - 1) h →
      ∃ k r : ℕ, k ≤ 20 * (h+B*m) ∧ h+B*m ≤ 64*k ∧ r*h ≤ k ∧ (k ≤ 128*h → r = 0) ∧
        WideAdmits (S.lengths e) (S.shape e) 2 (128*G) K (Fintype.card V - 1) h k r
          (12000*(h*(h+B*m))) := by
  obtain ⟨D,R,hD,fill⟩ := cover_strips Fibers.interval_principle
  obtain ⟨B₀,H,W,Q,J,E,g,n,hB,ok⟩ := Grid.Width.choose hD hK R
  refine ⟨B₀,H,32768,hB,?_⟩
  intro V _ T _ S m e hm B h lo hh budget fit
  have cfg := ok h hh
  obtain ⟨c,grid⟩ := Grid.Width.wider cfg (S.rooted e) hm lo budget
  have order : Fintype.card V = Fintype.card V - 1 + 1 := by
    have := S.order_eq e
    have : 0 < (S.lengths e).order := Nat.succ_pos _
    omega
  obtain ⟨M,I,A,size,used⟩ := Grid.prepare_wide S e hm grid.bands grid.gap grid.wide order fit hG
  obtain ⟨d⟩ := I.placement grid
  obtain ⟨outer,inner⟩ := Grid.Width.wide_strips d cfg c budget fit hG
  obtain ⟨ps,ho⟩ := fill outer
  obtain ⟨qs,hi⟩ := fill inner
  exact ⟨I.k,I.d,I.upper,I.lower,I.inner.copies.few,I.inner.copies.none.mp,
    d.wide_admits size ho hi fit hG used⟩

#print axioms wide_build

end Cut.Join
