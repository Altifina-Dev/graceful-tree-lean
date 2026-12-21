import Cut.Measured

/-! The finite lower bound of Section 17. This calculation uses the nearer
endpoint on each arm. It needs no trigonometric estimates. -/

namespace Cut.Spider
open List

def Balanced (as : Arms) (m : ℕ) :=
  ∀ xs ∈ as, m ≤ xs.length ∧ xs.length ≤ m+1

theorem pair_bounds {as : Arms} {m : ℕ} (h : Balanced as m) :
    m * as.length ≤ as.flatten.length ∧
    (m/2) * as.length ≤ pairs as ∧
    (m = 1 → as.flatten.length ≤ as.length + pairs as) := by
  induction as with
  | nil => simp [pairs]
  | cons xs as ih =>
    obtain ⟨hl,hu⟩ := h xs (mem_cons_self ..)
    obtain ⟨h₁,h₂,h₃⟩ := ih (fun z hz => h z (mem_cons_of_mem _ hz))
    have p : pairs (xs :: as) = xs.length / 2 + pairs as := by simp [pairs]
    rw [p,flatten_cons,length_append,length_cons,Nat.mul_succ,Nat.mul_succ]
    omega

theorem constant {m : ℕ} (hm : 2 ≤ m) :
    1 + 3 * bound (m+1) ≤ 7 * (m : ℤ) * ((m/2 : ℕ) : ℤ) := by
  by_cases h : m = 2
  · subst m; decide
  have h₁ : 4*bound (m+1) ≤ (m+(1:ℤ)+1)^2 := by
    unfold bound
    have hc : (((m+1+1)^2 : ℕ) : ℤ) = (m+(1:ℤ)+1)^2 := by simp
    rw [← hc]
    omega
  have h₂ : (m:ℤ) ≤ 3 * ((m/2 : ℕ) : ℤ) := by omega
  have h₃ : (3 : ℤ) ≤ m := by omega
  nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ m by omega),
    h₃,sq_nonneg ((m:ℤ)-3)]

theorem finite_bound {as : Arms} {c N a m : ℕ} (h : Labeled as c N)
    (ha : a ≤ N) (hm : 1 ≤ m) (balance : Balanced as m) :
    min (as.length^2) (N*(N-as.length)) ≤ 7*N*(1+missed as c a) := by
  have hb := basic h ha (l := m+1) (by omega) (fun xs hx => (balance xs hx).2)
  have he : as.flatten.length = N := by
    have := h.vertices.length_eq
    rw [length_cons,length_range] at this
    omega
  obtain ⟨hl, hp, hn⟩ := pair_bounds balance
  by_cases hm1 : m = 1
  · subst m
    rw [show bound (1+1) = 2 by decide] at hb
    have hh : N-as.length ≤ 7*(1+missed as c a) := by omega
    apply le_trans (min_le_right _ _)
    rw [Nat.mul_comm 7 N, Nat.mul_assoc]
    exact Nat.mul_le_mul_left N hh
  have hk := constant (show 2 ≤ m by omega)
  let d := ((m/2 : ℕ) : ℤ)
  have hd : 0 < d := by unfold d; omega
  have h₁ : d * as.length ≤ (pairs as : ℤ) := by
    unfold d
    rw [← Nat.cast_mul]
    omega
  have h₂ : (as.length : ℤ) ≤ 7 * (m:ℤ) * (1+(missed as c a : ℤ)) := by
    apply le_of_mul_le_mul_left _ hd
    have hz : (0:ℤ) ≤ 1 + (missed as c a : ℤ) := by omega
    have h₃ := hb.trans (mul_le_mul_of_nonneg_right hk hz)
    change _ ≤ 7 * (m:ℤ) * d * (1+(missed as c a : ℤ)) at h₃
    nlinarith only [h₁,h₃]
  have h₄ : as.length ≤ 7*m*(1+missed as c a) := by
    have heq : ((7*m*(1+missed as c a) : ℕ) : ℤ) = 7*(m:ℤ)*(1+(missed as c a : ℤ)) := by simp
    rw [← heq] at h₂
    omega
  calc
    _ ≤ as.length^2 := min_le_left _ _
    _ ≤ 7*m*(1+missed as c a)*as.length := by rw [sq]; exact Nat.mul_le_mul_right _ h₄
    _ = 7*(m*as.length)*(1+missed as c a) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hl.trans he.le))

end Cut.Spider

#print axioms Cut.Spider.finite_bound
