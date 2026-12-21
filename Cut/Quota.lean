import Cut.Assignment

/-!
Splitting a class inventory. We remove three even inventories. Their complement
receives all odd remainders and hence inherits both parities.
-/

namespace Cut.Hall
open Finset Walk

variable {D μ r n k : ℕ} {m : ℤ} {C : Counts}

private lemma choose_sum (J : Finset ℤ) (f : ℤ → ℤ) (hf : ∀ i, 0 ≤ f i)
    (t : ℤ) (ht : 0 ≤ t) (fit : t ≤ ∑ i ∈ J, f i) :
    ∃ g : ℤ → ℤ, (∀ i, 0 ≤ g i ∧ g i ≤ f i) ∧ (∀ i ∉ J, g i = 0) ∧ ∑ i ∈ J, g i = t := by
  induction J using Finset.induction_on generalizing t with
  | empty =>
    rw [sum_empty] at fit
    exact ⟨fun _ => 0, fun i => ⟨le_rfl, hf i⟩, fun _ _ => rfl, by rw [sum_empty]; omega⟩
  | @insert x J hx ih =>
    rw [sum_insert hx] at fit
    let a := min t (f x)
    have h := hf x
    have ha : 0 ≤ a ∧ a ≤ f x ∧ a ≤ t := by unfold a; omega
    have hj : 0 ≤ ∑ i ∈ J, f i := sum_nonneg fun i _ => hf i
    obtain ⟨g, hg, hz, hs⟩ := ih (t - a) (by omega) (by unfold a; omega)
    refine ⟨Function.update g x a, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = x
      · subst i
        rw [Function.update_self]
        exact ⟨ha.1, ha.2.1⟩
      · rw [Function.update_of_ne hi]
        exact hg i
    · intro i hi
      rw [mem_insert, not_or] at hi
      rw [Function.update_of_ne (show i ≠ x from hi.1)]
      exact hz i hi.2
    · have eq : ∑ i ∈ J, Function.update g x a i = ∑ i ∈ J, g i := by
        apply sum_congr rfl
        intro i hi
        exact Function.update_of_ne (show i ≠ x from fun e => hx (e ▸ hi)) ..
      rw [sum_insert hx, Function.update_self, eq, hs]
      omega

private lemma choose_pairs (J : Finset ℤ) (f g : ℤ → ℤ)
    (nonneg : ∀ i, 0 ≤ f i ∧ 0 ≤ g i) (t : ℤ) (ht : 0 ≤ t)
    (room : 2 * t + 2 * J.card ≤ ∑ i ∈ J, (f i + g i)) :
    ∃ x y : ℤ → ℤ, (∀ i, 0 ≤ x i ∧ 2 * x i ≤ f i ∧ 0 ≤ y i ∧ 2 * y i ≤ g i) ∧
      (∀ i ∉ J, x i = 0 ∧ y i = 0) ∧ ∑ i ∈ J, (x i + y i) = t := by
  let a := ∑ i ∈ J, f i / 2
  let b := ∑ i ∈ J, g i / 2
  have ha : 0 ≤ a := sum_nonneg fun i _ => by have := nonneg i; omega
  have hb : 0 ≤ b := sum_nonneg fun i _ => by have := nonneg i; omega
  have hab : t ≤ a + b := by
    have le : ∑ i ∈ J, (f i + g i) ≤ ∑ i ∈ J, (2 * (f i / 2 + g i / 2) + 2) :=
      sum_le_sum fun i _ => by omega
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at le
    rw [sum_add_distrib] at room
    unfold a b
    omega
  obtain ⟨x, hx, xz, xs⟩ := choose_sum J (fun i => f i / 2) (fun i => by
    have := nonneg i
    change 0 ≤ f i / 2
    omega)
    (min t a) (by omega) (min_le_right _ _)
  obtain ⟨y, hy, yz, ys⟩ := choose_sum J (fun i => g i / 2) (fun i => by
    have := nonneg i
    change 0 ≤ g i / 2
    omega)
    (t - min t a) (by omega) (show t - min t a ≤ b by omega)
  refine ⟨x, y, ?_, fun i hi => ⟨xz i hi, yz i hi⟩, ?_⟩
  · intro i
    have hx' := hx i
    have hy' := hy i
    omega
  · rw [sum_add_distrib, xs, ys]
    omega

def reserve (μ r : ℕ) (i : ℤ) := if i ∈ band μ then 100000 * (r : ℤ) ^ 3 else 0
def baseCost (μ r : ℕ) : ℤ := (4 * (μ : ℤ) + 2) * (100000 * r ^ 3)

theorem reserve_sum (small : μ ≤ D) :
    ∑ i ∈ band D, (reserve μ r i + reserve μ r i) = baseCost μ r := by
  rw [← sum_subset (Class.band_subset small) (by
    intro i _ hi
    simp [reserve, hi])]
  have hc : ((band μ).card : ℤ) = 2 * μ + 1 := by rw [band, Int.card_Icc]; omega
  calc
    _ = ∑ _ ∈ band μ, (100000 * (r : ℤ) ^ 3 + 100000 * r ^ 3) :=
      sum_congr rfl fun i hi => by simp [reserve, hi]
    _ = _ := by rw [sum_const, nsmul_eq_mul, hc, baseCost]; ring

/-- Enough donor supply for `m` classes, together with the two parities. -/
structure Pool (C : Counts) (D μ r : ℕ) (m : ℤ) (n : ℕ) : Prop where
  outside : ∀ i ∉ band D, C.1 i = 0 ∧ C.2 i = 0
  enough : ∀ i, m * reserve μ r i ≤ C.1 i ∧ m * reserve μ r i ≤ C.2 i
  parity : Parity (band D) C
  quota : total (band D) C = 2 * n

theorem Pool.demand (hd : 0 < D) (hr : 0 < r) (scale : D ≤ r * μ) (small : μ ≤ D)
    (H : Pool C D μ r 1 n) : Class.Demand C D μ r n := by
  refine ⟨hd, hr, scale, small, H.outside, ?_, ?_, H.parity, H.quota⟩
  · intro i
    have h := H.enough i
    have hr' : 0 ≤ (r : ℤ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) _
    unfold reserve at h
    split at h <;> omega
  · intro i hi
    simpa [reserve, hi] using H.enough i

private lemma take_even (small : μ ≤ D) (H : Pool C D μ r (m + 1) (n + k))
    (size : baseCost μ r ≤ 2 * (n : ℤ))
    (tail : m * baseCost μ r + (4 * D + 2) ≤ 2 * (k : ℤ)) :
    ∃ X : Counts, Pool X D μ r 1 n ∧ Pool (C - X) D μ r m k := by
  let f (i : ℤ) := C.1 i - (m + 1) * reserve μ r i
  let g (i : ℤ) := C.2 i - (m + 1) * reserve μ r i
  have hn (i : ℤ) : 0 ≤ f i ∧ 0 ≤ g i := by
    have := H.enough i
    unfold f g
    omega
  let t := (n : ℤ) - baseCost μ r / 2
  have he : 2 * t + baseCost μ r = 2 * n := by
    have hb : (2 : ℤ) ∣ baseCost μ r :=
      ⟨(2 * μ + 1) * (100000 * r ^ 3), by unfold baseCost; ring⟩
    unfold t
    omega
  have hroom : 2 * t + 2 * (band D).card ≤ ∑ i ∈ band D, (f i + g i) := by
    have hc : ((band D).card : ℤ) = 2 * D + 1 := by rw [band, Int.card_Icc]; omega
    have eq (i : ℤ) : f i + g i = (C.1 i + C.2 i) -
        (m + 1) * (reserve μ r i + reserve μ r i) := by unfold f g; ring
    simp only [eq, sum_sub_distrib, ← mul_sum, reserve_sum small]
    have hq := H.quota
    rw [total, Nat.cast_add] at hq
    rw [add_mul, one_mul]
    omega
  obtain ⟨x, y, bounds, support, hx⟩ := choose_pairs (band D) f g hn t (by omega) hroom
  let X : Counts := (fun i => reserve μ r i + 2 * x i, fun i => reserve μ r i + 2 * y i)
  have out (i : ℤ) (hi : i ∉ band D) : X.1 i = 0 ∧ X.2 i = 0 := by
    have hu : i ∉ band μ := fun h => hi (Class.band_subset small h)
    simp [X, reserve, hu, (support i hi).1, (support i hi).2]
  have even (i : ℤ) : (2 : ℤ) ∣ X.1 i ∧ (2 : ℤ) ∣ X.2 i := by
    simp only [X, reserve]
    split <;> omega
  have par : Parity (band D) X :=
    ⟨dvd_sum (fun i _ => (even i).1), dvd_sum (fun i _ => (even i).2),
      dvd_sum (fun i _ => dvd_mul_of_dvd_right (dvd_add (even i).1 (even i).2) i)⟩
  have qx : total (band D) X = 2 * n := by
    have eq (i : ℤ) : X.1 i + X.2 i = (reserve μ r i + reserve μ r i) +
        2 * (x i + y i) := by simp only [X]; ring
    unfold total
    simp only [eq]
    rw [sum_add_distrib, ← mul_sum, reserve_sum small, hx, add_comm, he]
  refine ⟨X, ⟨out, ?_, par, qx⟩, ⟨?_, ?_, H.parity.sub par, ?_⟩⟩
  · intro i
    have := bounds i
    simp only [X, one_mul]
    omega
  · intro i hi
    simp [out i hi, (H.outside i hi).1, (H.outside i hi).2]
  · intro i
    have h := bounds i
    simp only [f, g, add_mul, one_mul] at h
    simp only [X, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
    omega
  · have eq : total (band D) (C - X) = total (band D) C - total (band D) X := by
      simp only [total, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sum_add_distrib, sum_sub_distrib]
      abel
    rw [eq, H.quota, qx, Nat.cast_add]
    omega

/-- The first class absorbs the possible one unmatched leaf per parent.
Its slack is the number of parent positions at offsets from `-D` through `D`. -/
theorem four_classes {n₀ n₁ n₂ n₃ : ℕ}
    (hd : 0 < D) (hr : 0 < r) (scale : D ≤ r * μ) (small : μ ≤ D)
    (H : Pool C D μ r 4 (n₀ + n₁ + n₂ + n₃))
    (s₀ : baseCost μ r + (4 * D + 2) ≤ 2 * (n₀ : ℤ))
    (s₁ : baseCost μ r ≤ 2 * (n₁ : ℤ)) (s₂ : baseCost μ r ≤ 2 * (n₂ : ℤ))
    (s₃ : baseCost μ r ≤ 2 * (n₃ : ℤ)) :
    ∃ C₀ C₁ C₂ C₃ : Counts, C₀ + C₁ + C₂ + C₃ = C ∧
      Class.Demand C₀ D μ r n₀ ∧ Class.Demand C₁ D μ r n₁ ∧
      Class.Demand C₂ D μ r n₂ ∧ Class.Demand C₃ D μ r n₃ := by
  rw [Nat.add_comm _ n₃] at H
  obtain ⟨C₃, h₃, rem₃⟩ := take_even (m := 3) small H s₃ (by omega)
  rw [Nat.add_comm _ n₂] at rem₃
  obtain ⟨C₂, h₂, rem₂⟩ := take_even (m := 2) small rem₃ s₂ (by omega)
  rw [Nat.add_comm n₀ n₁] at rem₂
  obtain ⟨C₁, h₁, rem₁⟩ := take_even (m := 1) small rem₂ s₁ (by omega)
  exact ⟨_, C₁, C₂, C₃, by abel, Pool.demand hd hr scale small rem₁,
    Pool.demand hd hr scale small h₁, Pool.demand hd hr scale small h₂,
    Pool.demand hd hr scale small h₃⟩

#print axioms four_classes

end Cut.Hall
