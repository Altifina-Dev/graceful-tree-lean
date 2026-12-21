import Cut.LowerCountInputs
import Cut.LowerCountLog
import Cut.LowerCountProduct
import Cut.CountWidth
import Cut.FineOpenBuild
import Cut.FinePass

/-!
For a given accuracy choose the reciprocal scale before the joining
and opening thresholds. The grid choice for each tree then leaves
enough positions for free passes at a sufficiently large width.
-/

namespace Cut.Count

open G57

universe u

theorem lower_words_of_many (many : Many) (a : ℕ) (ha : 2 ≤ a) :
    ∃ C : ℕ, 1 ≤ C ∧
    ∀ {V : Type u} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
      (S : TreeSkeleton T) {N m s : ℕ} (e : Fin m ≃ S.chains.Chain),
      T.IsTree → Fintype.card V = N+1 → 0 < m → 1 ≤ s → s ≤ 3*m → C*m ≤ N →
      ∃ r M : ℕ, (s = 1 → r*N ≤ C*m^2) ∧ (C*m^2 ≤ N*s → a*r ≤ s) ∧
        0 < M ∧ (1 - 1/(a:ℝ))*((N:ℝ)/2)*Real.log ((N:ℝ)*s) ≤ Real.log M ∧
        Join.FineFamily (S.lengths e) (S.shape e) N r M := by
  let d := 3*a
  have hd : 2 ≤ d := by unfold d; omega
  let G := 10^7*d
  have hg : 10^7 ≤ G := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨K₀,k₀,h₀,P,join⟩ :=
    Join.fine_family Fibers.interval_principle 2 (128*G) (by decide) (by omega)
  obtain ⟨B₀,H,M,hB,build⟩ := Join.fine_all.{u} G (K₀+1) hg (by omega)
  obtain ⟨n₀,choose⟩ := many (1/(d:ℝ)) (by positivity)
  obtain ⟨C,c,run⟩ := width d G B₀ (H+h₀+k₀+n₀+1) M P hd le_rfl hB
  obtain ⟨L,log⟩ := width_log d C (by omega) c
  refine ⟨C+2^L,c.trans (Nat.le_add_right _ _),?_⟩
  intro V _ T _ S N m s e ht order hm hs lim big
  have bound : C*m ≤ N := (Nat.mul_le_mul_right m (Nat.le_add_right _ _)).trans big
  have large : 2^L ≤ N := (Nat.le_add_left _ _).trans
    ((Nat.le_mul_of_pos_right _ hm).trans big)
  have hn : 0 < N := lt_of_lt_of_le (by positivity) large
  obtain ⟨B,h,lo,hh,budget,fit,checks⟩ := run hm hs lim bound
  have op := build T S e ht (by omega) B h lo (by omega)
  rw [order,Nat.add_sub_cancel] at op
  obtain ⟨k,r,hk,hw,hr,hz,ok⟩ := op budget fit
  obtain ⟨bigk,few,span,fixed,price,free⟩ := checks k r hk hw hr hz
  obtain ⟨X,pos,valid,separate,rich⟩ := choose (2*k-1) (k-1) (by omega) (by omega)
  obtain ⟨t,R,hR,size,_,fam⟩ := join ((S.order_eq e).trans order)
    (by omega) (by omega) (by omega) few ok X valid separate
  have card : 0 < X.card := Finset.card_pos.mpr pos
  refine ⟨r,X.card^(2*t),?_,?_,by positivity,?_,fam⟩
  · intro one
    exact (fixed one).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · intro cost
    have le := price ((Nat.mul_le_mul_right (m^2) (Nat.le_add_right _ _)).trans cost)
    exact (Nat.mul_le_mul_right r (show a ≤ d by unfold d; omega)).trans le
  · exact pass_log ha rfl hn hs (log large hs (by omega) span)
      (free t R hR size) rich card le_rfl

#print axioms lower_words_of_many

end Cut.Count
