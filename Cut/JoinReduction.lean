import Cut.JoinInputs
import Cut.Construction

/-!
The remaining opening construction in the long-chain case. The scale
already forces the width to be sufficiently large for joining.
-/

namespace Cut.Join

open List Exchange G57

universe u

def Admits {m : ℕ} (L : ChainLengths m) (p : SkeletonShape m)
    (C D K N h k r : ℕ) : Prop :=
  ∃ (n₁ n₂ A B : ℕ) (u : Layout (2*k-1) N n₁ n₂ A B)
    (cs : List Link) (xs ys : List Aux) (stem aux : Paths)
    (tip : Option (Fin m) → ℕ) (short : List (Fin m)) (name : ℕ → Fin m)
    (w : Fin m → List Edge),
    3 ∣ 2*k-1 ∧ N ≤ D*k*h ∧ k*h ≤ C*(N+1-n₁-n₂) ∧
    Openings u (range (n₁-k)) (range (n₂-k)) L p r cs xs ys tip short name w stem aux ∧
    Conditions u L p K D h cs xs ys tip name stem aux

def Build : Prop :=
  ∃ C D K₀ : ℕ, 0 < C ∧ 0 < D ∧ ∀ K, K₀ ≤ K → ∃ B H : ℕ, 0 < B ∧
    ∀ {V : Type u} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj],
    ∀ (S : TreeSkeleton T) {m : ℕ} (e : Fin m ≃ S.chains.Chain),
      T.IsTree → 3 ≤ m → ∀ h, H ≤ h → Scale.Fits (10^7) B m (Fintype.card V - 1) h →
      ∃ k r : ℕ, k ≤ 20 * (h+B*m) ∧ r*h ≤ k ∧ (k ≤ 128*h → r = 0) ∧
        Admits (S.lengths e) (S.shape e) C D K (Fintype.card V - 1) h k r

theorem chain_construction (intervals : IntervalPrinciple) (build : Build.{u}) :
    ChainConstruction.{u} := by
  obtain ⟨C,D,K₀,hC,hD,build⟩ := build
  obtain ⟨K₁,k₀,h₀,close⟩ := close_of_intervals intervals C D hC hD
  obtain ⟨B,H,hB,run⟩ := build (K₀+K₁) (by omega)
  refine ⟨B,H+h₀+D*k₀+3,hB,by omega,?_⟩
  intro V _ T _ S m e ht hm h hh fit
  obtain ⟨k,r,hk,hr,hz,n₁,n₂,A,B',u,cs,xs,ys,stem,aux,tip,short,name,w,hp,size,
    free,op,hc⟩ := run T S e ht hm h (by omega) fit
  have large : k₀ ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ hD
    apply Nat.le_of_mul_le_mul_right _ (show 0 < h by omega)
    calc
      D * k₀ * h ≤ h * h := Nat.mul_le_mul_right _ (by omega)
      _ ≤ h * (h + B*m) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 10^7 * (h * (h+B*m)) := Nat.le_mul_of_pos_left _ (by decide)
      _ ≤ Fintype.card V - 1 := fit.lower
      _ ≤ D * k * h := size
  have few : 2*r < k := by
    have := u.positive
    have := Nat.mul_le_mul_left r (show 3 ≤ h by omega)
    omega
  have order := S.order_eq e
  have hcard : Fintype.card V = Fintype.card V - 1 + 1 := by
    have : 0 < (S.lengths e).order := Nat.succ_pos _
    omega
  refine ⟨k,r,hk,hr,hz,?_⟩
  exact hcard.symm ▸ close (order.trans hcard) (by omega) large (by omega) hp size free few op hc

theorem long_of_openings (intervals : IntervalPrinciple) (build : Build.{u}) :
    LongChains.{u} :=
  long_of_indexed (chain_construction intervals build)

#print axioms chain_construction
#print axioms long_of_openings

end Cut.Join
