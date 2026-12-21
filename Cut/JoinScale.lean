import Cut.Join
import Mathlib.Tactic.Ring

/-!
Numerical choices in the joining lemma. We use 1/C as a lower bound
for the unused fraction and D as an integral upper bound. The width
p is 2k-1, divisible by three. We reserve M pairs at each boundary.
-/

namespace Cut.Join

open List Exchange Packets Transfers

def weight (D : ℕ) := 20 * (D + 1)
def reserve (C D : ℕ) := 128 * C * weight D
def threshold (F C D : ℕ) :=
  F * reserve C D * D + 8 * D + (2 * (reserve C D + 1) + 1) * weight D

/-- Inputs of the size calculation. The demand bound follows by summing
the lower bounds on the selected connection lengths. -/
structure Fit (C D K N h k s n₁ n₂ : ℕ) : Prop where
  positive : 0 < C
  degree : 0 < D
  width : 2 ≤ k
  divisible : 3 ∣ 2 * k - 1
  outer : 2 * k - 1 ≤ n₁
  inner : 2 * k - 1 ≤ n₂
  size : N ≤ D * k * h
  free : k * h ≤ C * (N + 1 - n₁ - n₂)
  passes : 2 * (2 * k - 1) ∣ N + 1 - n₁ - n₂
  demand : s * (K * h) ≤ N

/-- A is the number of outer passes remaining after the R transfer
rounds. B is the total number of inner passes. -/
structure Allocation (F V L C D N h k s n₁ n₂ v R A B : ℕ) : Prop where
  large : V ≤ v
  odd : v % 2 = 1
  width : 3 * v = 2 * k - 1
  size : n₁ + 2 * (4 * R + A) * (3 * v) + (n₂ + 2 * B * (3 * v)) = N + 1
  room : F * (s * reserve C D) ≤ 3 * v
  enough : weight D * h ≤ R * reserve C D
  outer : L ≤ A
  inner : L ≤ B
  outerCredit : 2 * (4 * R + A) ≤ D * h + 2
  innerCredit : 2 * B + 1 ≤ D * h + 2
  sparse : 8 * s ≤ k

variable {F V L C D K N h k s n₁ n₂ : ℕ}

private theorem pass_counts (fit : Fit C D K N h k s n₁ n₂)
    (hh : 128 * C * (L + 8) ≤ h) :
    ∃ T, n₁ + n₂ + 2 * T * (2 * k - 1) = N + 1 ∧ T ≤ D * h ∧
      8 * (h / (128 * C) + 1) + 2 * L ≤ T := by
  have hc := fit.positive
  have hk := fit.width
  have ho := fit.outer
  have free := fit.free
  have prod := Nat.mul_pos (show 0 < k by omega) (show 0 < h by
    have := Nat.mul_pos (show 0 < 128 * C by omega) (show 0 < L + 8 by omega)
    omega)
  obtain ⟨T,ht⟩ := fit.passes
  have hn : n₁ + n₂ ≤ N + 1 := by
    by_contra hn
    rw [show N + 1 - n₁ - n₂ = 0 by omega, Nat.mul_zero] at free
    omega
  have eq : n₁ + n₂ + 2 * T * (2 * k - 1) = N + 1 := by
    rw [show 2 * T * (2 * k - 1) = 2 * (2 * k - 1) * T by ring, ← ht]
    omega
  refine ⟨T,eq,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    calc
      k * T ≤ 2 * (2 * k - 1) * T := Nat.mul_le_mul_right T (by omega)
      _ = N + 1 - n₁ - n₂ := ht.symm
      _ ≤ N := by omega
      _ ≤ D * k * h := fit.size
      _ = k * (D * h) := by ring
  · have lower : h ≤ 4 * C * T := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
      calc
        k * h ≤ C * (N + 1 - n₁ - n₂) := free
        _ = C * (2 * (2 * k - 1) * T) := by rw [ht]
        _ ≤ C * (2 * (2 * k) * T) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
        _ = k * (4 * C * T) := by ring
    let P := 128 * C
    have hP : 0 < P := by unfold P; omega
    have a : P * L + 8 * P ≤ h := by
      change P * (L + 8) ≤ h at hh
      rw [Nat.mul_add, Nat.mul_comm P 8] at hh
      exact hh
    have b : P * (h / P) ≤ h := Nat.mul_div_le _ _
    have c : 32 * h ≤ P * T := by
      calc
        _ ≤ 32 * (4 * C * T) := Nat.mul_le_mul_left 32 lower
        _ = P * T := by unfold P; ring
    apply Nat.le_of_mul_le_mul_left _ hP
    change P * (8 * (h / P + 1) + 2 * L) ≤ P * T
    rw [show P * (8 * (h / P + 1) + 2 * L) =
      8 * (P * (h / P)) + 8 * P + 2 * (P * L) by ring]
    omega

theorem allocate (fit : Fit C D K N h k s n₁ n₂)
    (hK : threshold F C D ≤ K) (hk : 3 * V ≤ k)
    (hh : 128 * C * (L + 8) ≤ h) :
    ∃ v R A B, Allocation F V L C D N h k s n₁ n₂ v R A B := by
  obtain ⟨T,size,upper,lower⟩ := pass_counts fit hh
  obtain ⟨v,hv⟩ := fit.divisible
  have hc := fit.positive
  have hd := fit.degree
  have hk' := fit.width
  have hh' : 0 < h := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hh
  have hs : s * K ≤ D * k := by
    apply Nat.le_of_mul_le_mul_right _ hh'
    rw [Nat.mul_assoc]
    exact fit.demand.trans fit.size
  unfold threshold at hK
  let R := h / (128 * C) + 1
  let A := T / 2 - 4 * R
  let B := T - T / 2
  change 8 * R + 2 * L ≤ T at lower
  have he : 4 * R + A + B = T := by unfold A B; omega
  refine ⟨v,R,A,B,⟨by omega,by omega,hv.symm,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [hv, ← he] at size
    convert size using 1
    ring
  · apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ = s * (F * reserve C D * D) := by ring
      _ ≤ s * K := Nat.mul_le_mul_left _ (by omega)
      _ ≤ D * k := hs
      _ = k * D := Nat.mul_comm _ _
      _ ≤ 3 * v * D := Nat.mul_le_mul_right _ (by omega)
  · calc
      _ ≤ weight D * (128 * C * R) :=
        Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ h (show 0 < 128 * C by omega)).le
      _ = R * reserve C D := by unfold reserve; ring
  · unfold A
    omega
  · unfold B
    omega
  · unfold A
    omega
  · unfold B
    omega
  · apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ = s * (8 * D) := by ring
      _ ≤ s * K := Nat.mul_le_mul_left _ (by omega)
      _ ≤ D * k := hs
      _ = k * D := Nat.mul_comm _ _

#print axioms allocate

/-- Every credited piece uses at most four original paths and eight
marked ends. The extra edge of an inner join is included in the credit. -/
theorem credit_bound {q : ℕ} (hh : 0 < h)
    (hq : q ≤ 4 * (D * h) + 8 * (D * h + 2)) : q ≤ weight D * h := by
  rw [weight, Nat.mul_assoc 20, Nat.succ_mul D]
  omega

theorem target_bound {z : ℕ} (hK : threshold F C D ≤ K)
    (hz : K * h ≤ weight D * h + 2 * z) :
    weight D * h * (reserve C D + 1) ≤ z := by
  have hl : (2 * (reserve C D + 1) + 1) * weight D ≤ K := by
    unfold threshold at hK
    omega
  have he := (Nat.mul_le_mul_right h hl).trans hz
  rw [show (2 * (reserve C D + 1) + 1) * weight D * h =
    weight D * h + 2 * (weight D * h * (reserve C D + 1)) by ring] at he
  omega

/-- Choose the numbers of passes before computing packet values. For
every balanced packet input within the bounds, assign packets first and
allow the prescribed meetings to be chosen afterwards. -/
def ScaledAssembly : Prop :=
  ∃ F V L : ℕ, 0 < F ∧
    ∀ {C D K N h k s n₁ n₂ : ℕ} {old₁ old₂ : List ℕ},
      Fit C D K N h k s n₁ n₂ → threshold F C D ≤ K →
      3 * V ≤ k → 128 * C * (L + 8) ≤ h →
      old₁.Perm (range (n₁ - k)) → old₂.Perm (range (n₂ - k)) →
      ∃ v R A B, Allocation F V L C D N h k s n₁ n₂ v R A B ∧
        ∀ {t : ℕ} {a b y : ℕ → ℕ},
        (∀ i < s, K * h ≤ weight D * h + 2 * a i) →
        (∀ i < t, 0 < b i) → (∀ i < t, b i ≤ weight D * h) →
        total a s = total b t → Inside 0 (3 * v) ((range (2 * t)).map y) →
        ∃ j d, Plan a b s t (weight D * h) (reserve C D) j d ∧
          ∀ mate : ℕ → ℕ, ((range (3 * v)).map mate).Perm (range (3 * v)) →
          ∃ ps qs len, Adjusted (3 * v) (4 * R + A) s t (reserve C D) a b j y len ∧
            Joined (3 * v) k N n₁ n₂ (4 * R + A) B old₁ old₂ mate ps qs len

theorem scaled_assembly (h : IntervalPrinciple) : ScaledAssembly := by
  obtain ⟨F,V,L,hf,assemble⟩ := assembly_of_intervals h
  refine ⟨F,V,L,hf,?_⟩
  intro C D K N h k s n₁ n₂ old₁ old₂ fit hK hk hh ho hi
  obtain ⟨v,R,A,B,alloc⟩ := allocate fit hK hk hh
  have hc := fit.positive
  have hh' : 0 < h := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hh
  have hw : 0 < weight D := by unfold weight; omega
  have hm : 0 < reserve C D := Nat.mul_pos (by omega) hw
  refine ⟨v,R,A,B,alloc,?_⟩
  intro t a b y large pos bound balance ends
  exact assemble v alloc.large alloc.odd alloc.width (alloc.width.symm ▸ fit.outer)
    (alloc.width.symm ▸ fit.inner) alloc.size ho hi (Nat.mul_pos hw hh') hm
    alloc.room alloc.enough alloc.outer alloc.inner (fun i h => target_bound hK (large i h))
    pos bound balance ends

#print axioms scaled_assembly

end Cut.Join
