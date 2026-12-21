import Cut.WideBuild
import Cut.WidePathAdmits
import Cut.WidePathMany

/-! The two opening constructions at a common threshold. -/

namespace Cut.Join

open G57

universe u

theorem wide_all (G K : ℕ) (hG : 10^7 ≤ G) (hK : 1 ≤ K) :
    ∃ B₀ H M : ℕ, 0 < B₀ ∧
    ∀ {V : Type u} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
      (S : TreeSkeleton T) {m : ℕ} (e : Fin m ≃ S.chains.Chain),
      T.IsTree → 2 ≤ Fintype.card V → ∀ B h, B₀ ≤ B → H ≤ h →
      (B = B₀ ∨ M * B * (Nat.log 2 (Fintype.card V - 1) + 1) ≤ h) →
      Scale.Fits G B m (Fintype.card V - 1) h →
      ∃ k r : ℕ, k ≤ 20 * (h+B*m) ∧ h+B*m ≤ 64*k ∧ r*h ≤ k ∧ (k ≤ 128*h → r = 0) ∧
        WideAdmits (S.lengths e) (S.shape e) 2 (128*G) K (Fintype.card V - 1) h k r
          (12000*(h*(h+B*m))) := by
  obtain ⟨B₀,H,M,hB,run⟩ := wide_build.{u} G K hG hK
  obtain ⟨J,path⟩ := One.path_build G K hG
  refine ⟨B₀,H+J+B₀+3,M+1,hB,?_⟩
  intro V _ T _ S m e ht hn B h lo hh budget fit
  rcases one_or_many S e ht hn with rfl | many
  · have hb : B ≤ h := by
      rcases budget with rfl | big
      · omega
      exact (Nat.le_mul_of_pos_left B (Nat.succ_pos M)).trans
        ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans big)
    obtain ⟨k,hk,kh,op⟩ := path (S.lengths e) (S.shape e) (S.rooted e)
      ((S.order_eq e).trans (by omega)) (by omega) hb fit
    exact ⟨k,0,by omega,by omega,by simp,fun _ => rfl,op⟩
  · apply run T S e many B h lo (by omega) _ fit
    exact budget.imp_right fun big => (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right B (Nat.le_succ M))).trans big

#print axioms wide_all

end Cut.Join
