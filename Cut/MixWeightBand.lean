import Cut.MixWeightLedger

/-!
Count old lengths in a half-open interval. Truncation uses the
exact endpoints 0 and H, including the possible old length zero.
-/

noncomputable section
namespace Cut.MixWeight

open Finset

def prefixMass (H : ℤ) (m : ℤ → ℝ) (k : ℤ) :=
  ∑ x ∈ ranks H, m x * cut k x

def band (H : ℤ) (m : ℤ → ℝ) (a b : ℤ) :=
  ∑ x ∈ ranks H with a ≤ x ∧ x < b, m x

def cap (H k : ℤ) := max 0 (min H k)

def Uniform (H : ℤ) (m : ℤ → ℝ) (β E : ℝ) :=
  ∀ k : ℤ, 0 ≤ k → k ≤ H → |prefixMass H m k - β*k| ≤ E

def Point (H : ℤ) (m : ℤ → ℝ) (A : ℝ) :=
  ∀ x ∈ ranks H, 0 ≤ m x ∧ m x ≤ A

variable {H a b j : ℤ} {m : ℤ → ℝ} {β E A : ℝ}

theorem Case.uniform {T : Case} (v : T.Valid) (h : 0 < H) (d t s : ℕ)
    (eq : ∀ k, 0 ≤ k → k ≤ H → prefixMass H m k = T.ledger H k d t s) :
    Uniform H m ((d+t+s : ℕ)/(H : ℝ)) (T.error H d s) := by
  intro k i z
  rw [eq k i z,div_mul_eq_mul_div,mul_div_assoc]
  exact discrepancy v (show Test H k from ⟨h,i,z⟩) d t s

theorem band_eq (m : ℤ → ℝ) (le : a ≤ b) :
    band H m a b = prefixMass H m b - prefixMass H m a := by
  rw [band,sum_filter,prefixMass,prefixMass,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  unfold cut
  split_ifs <;> first | omega | ring

theorem cap_prefix (H : ℤ) (m : ℤ → ℝ) (k : ℤ) :
    prefixMass H m (cap H k) = prefixMass H m k := by
  apply sum_congr rfl
  intro x hx
  have := mem_ranks.mp hx
  rw [cut,cut]
  simp only [show x < cap H k ↔ x < k by unfold cap; omega]

theorem Uniform.interval (u : Uniform H m β E) (h : 0 ≤ H) (le : a ≤ b) :
    |band H m a b - β*(cap H b - (cap H a : ℝ))| ≤ 2*E := by
  have e (k : ℤ) : |prefixMass H m k - β*cap H k| ≤ E := by
    have d := u (cap H k) (by unfold cap; omega) (by unfold cap; omega)
    rw [cap_prefix] at d
    exact d
  rw [band_eq m le,abs_le]
  have := abs_le.mp (e a)
  have := abs_le.mp (e b)
  constructor <;> linarith

theorem Point.interval (u : Point H m A) (ha : 0 ≤ A) (le : a ≤ b) :
    0 ≤ band H m a b ∧ band H m a b ≤ (b-(a : ℝ))*A := by
  let s := (ranks H).filter (fun x => a ≤ x ∧ x < b)
  have c : (s.card : ℝ) ≤ b-(a : ℝ) := by
    have sub : s ⊆ Ico a b := fun _ hx => mem_Ico.mpr (mem_filter.mp hx).2
    have k := card_le_card sub
    rw [Int.card_Ico] at k
    have w : (s.card : ℤ) ≤ b-a := by omega
    exact_mod_cast w
  constructor
  · exact sum_nonneg (fun _ hx => (u _ (mem_filter.mp hx).1).1)
  have g := sum_le_card_nsmul s m A (fun x hx => (u x (mem_filter.mp hx).1).2)
  rw [nsmul_eq_mul] at g
  exact g.trans (mul_le_mul_of_nonneg_right c ha)

theorem Point.shift (u : Point H m A) (ha : 0 ≤ A) (le : a ≤ b) (g : 0 ≤ j) :
    |band H m (a+j) (b+j) - band H m a b| ≤ j*A := by
  have p := u.interval (a := a) (b := a+j) ha (by omega)
  have q := u.interval (a := b) (b := b+j) ha (by omega)
  simp only [band_eq m le,band_eq m (show a+j ≤ b+j by omega),
    band_eq m (show a ≤ a+j by omega),band_eq m (show b ≤ b+j by omega),Int.cast_add] at p q ⊢
  rw [abs_le]
  constructor <;> linarith

#print axioms Case.uniform
#print axioms Uniform.interval
#print axioms Point.shift

end Cut.MixWeight
