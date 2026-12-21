import Cut.MixWeightPrepare

/-! A threshold on the number of sites controls their labels
independently of every choice of mobile vertices. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


variable {M L q u k l : ℕ} {ε α τ ω : ℝ}

theorem sites_bound (L : ℕ) (wp : 0 < ω) :
    ∃ t : ℕ, 0 < t ∧ ∀ M N n : ℕ, N ≤ 2*M → t*n ≤ N →
      (((5*n : ℤ)*MixOpen.stride L : ℤ) : ℝ) ≤ ω^2*(M+1) := by
  obtain ⟨r,_,use⟩ := site_threshold wp
  refine ⟨r*(5*L^3)+1,by omega,?_⟩
  intro M N n high small
  have enough : r*(5*n*L^3) ≤ N := by
    refine le_trans ?_ small
    rw [add_mul,one_mul,show r*(5*n*L^3) = r*(5*L^3)*n by ring]
    exact Nat.le_add_right _ _
  have g := use _ _ _ high enough
  unfold MixOpen.stride
  push_cast at g ⊢
  exact g

theorem Large.windows_fit (h : Large M k u ε τ ω)
    (low : 2*α*(M+1) ≤ (l : ℝ)) (small : τ ≤ 2*α) :
    windowCount (M+1) τ ≤ l := by
  have m := h.windows.2
  push_cast at m
  exact Nat.cast_le (α := ℝ) |>.mp
    (m.trans ((mul_le_mul_of_nonneg_right small (by positivity)).trans low))

theorem enough (h : 0 < ε) (w : 0 < τ) (q k L : ℕ) :
    ∃ m t : ℕ, 0 < t ∧ ∀ M u N n : ℕ, m ≤ M → M+1 ≤ q*u → N ≤ 2*M → t*n ≤ N →
      Large M k u ε τ (frequency ε q) ∧
        (((5*n : ℤ)*MixOpen.stride L : ℤ) : ℝ) ≤ (frequency ε q)^2*(M+1) := by
  have p := (frequency_bounds h q).1
  obtain ⟨m,order⟩ := large q k h w p
  obtain ⟨t,pos,range⟩ := sites_bound L p
  exact ⟨m,t,pos,fun M u N n big cut high small =>
    ⟨order M u big cut,range M N n high small⟩⟩

#print axioms enough
#print axioms Large.windows_fit

end Cut.MixWeight
