import Cut.WidthLoss

/-!
A run in the common bands is increasing from its start, and if
joined, increasing from its other end as well. Across the two middle
positions we need no comparison. The count includes a cut through an
endpoint for the prefix estimates, even when its charge vanishes.
-/

namespace Cut.Join.Grid.Width

open Finset

variable {n T R K D t : ℕ} {r : ℕ → ℕ} {w : Run}

theorem cuts_anti (h : ∀ i, i < n → r (i+1) ≤ r i) :
    cuts t r n ≤ 1 := by
  have aux (k : ℕ) (hk : k ≤ n) :
      cuts t r k + (if r 0 < t then 1 else 0) = (if r k < t then 1 else 0) := by
    induction k with
    | zero => simp [cuts]
    | succ k ih =>
      have := h k hk
      have := ih (by omega)
      unfold cuts at *
      rw [sum_range_succ]
      unfold cut at *
      split_ifs at * <;> omega
  have := aux n le_rfl
  split_ifs at this <;> omega

theorem cuts_split (r : ℕ → ℕ) (t n k : ℕ) :
    cuts t r (n+k) = cuts t r n + cuts t (fun i => r (n+i)) k := by
  rw [cuts,cuts,cuts,sum_range_add]
  simp only [Nat.add_assoc]

structure BandPath (T R K D : ℕ) (w : Run) (r : ℕ → ℕ) : Prop where
  positive : 0 < K
  small : (K+1)*R ≤ D
  start : T ≤ r 0 + D ∧ r 0 < T+R
  finish : w.joined = true → T ≤ r (w.n+1) + D ∧ r (w.n+1) < T+R
  window : ∀ i, 1 ≤ i → i ≤ w.n →
    T+w.band K i*R ≤ r i ∧ r i < T+(w.band K i+1)*R

abbrev length (w : Run) := w.n + w.joined.toNat

namespace BandPath

variable (b : BandPath T R K D w r)
include b

theorem bounds (i : ℕ) (hi : i ≤ length w) :
    T+w.band K i*R ≤ r i + D ∧ r i < T+(w.band K i+1)*R := by
  by_cases hz : i = 0
  · subst i
    simpa [Run.band] using b.start
  by_cases hn : i ≤ w.n
  · obtain ⟨hl,hu⟩ := b.window i (by omega) hn
    exact ⟨hl.trans (Nat.le_add_right _ _),hu⟩
  have hj : w.joined = true := by
    by_contra ht
    simp [length,ht] at hi
    omega
  have he : i = w.n+1 := by simp [length,hj] at hi; omega
  rw [he]
  simpa [Run.band,hj] using b.finish hj

theorem step (i : ℕ) (hi : i < length w) :
    max (r i) (r (i+1)) - min (r i) (r (i+1)) ≤ 2*D := by
  have pos := b.positive
  have hs : w.band K i ≤ w.band K (i+1)+K ∧ w.band K (i+1) ≤ w.band K i+K := by
    unfold Run.band
    split
    · omega
    · rw [Nat.succ_mul]; omega
  obtain ⟨l₁,u₁⟩ := b.bounds i hi.le
  obtain ⟨l₂,u₂⟩ := b.bounds (i+1) hi
  have h₁ := Nat.mul_le_mul_right R (Nat.succ_le_succ hs.1)
  have h₂ := Nat.mul_le_mul_right R (Nat.succ_le_succ hs.2)
  simp only [Nat.succ_eq_add_one] at h₁ h₂
  rw [Nat.add_assoc,Nat.add_mul (w.band K (i+1)) (K+1)] at h₁
  rw [Nat.add_assoc,Nat.add_mul (w.band K i) (K+1)] at h₂
  have := b.small
  omega

theorem increasing (i : ℕ) (hi : i < w.n)
    (ht : w.joined = false ∨ 2*(i+1) ≤ w.n+1) : r i ≤ r (i+1) := by
  have pos := b.positive
  have hs : w.band K i+1 ≤ w.band K (i+1) := by
    unfold Run.band
    split
    · simp_all only [Bool.true_eq_false,false_or]
      omega
    · rw [Nat.succ_mul]; omega
  have le := Nat.mul_le_mul_right R hs
  have ht' : i ≤ length w := by unfold length; omega
  have := (b.bounds i ht').2
  have := (b.window (i+1) (by omega) hi).1
  omega

theorem decreasing (hj : w.joined = true) (i : ℕ) (hi : i ≤ w.n)
    (ht : w.n+1 ≤ 2*i) : r (i+1) ≤ r i := by
  have hs : w.band K (i+1)+1 ≤ w.band K i := by
    simp only [Run.band,hj,if_true]
    omega
  have le := Nat.mul_le_mul_right R hs
  have := (b.bounds (i+1) (by simp [length,hj,hi])).2
  have := (b.window i (by omega) hi).1
  omega

theorem count (t : ℕ) : cuts t r (length w) ≤ 3 := by
  cases hj : w.joined with
  | false =>
    rw [length,hj,Bool.toNat_false,Nat.add_zero]
    exact (cuts_mono (fun i hi => b.increasing i hi (Or.inl hj))).trans (by decide)
  | true =>
    let k := (w.n+1)/2
    have le : k ≤ w.n := by unfold k; omega
    have a : cuts t r k ≤ 1 := by
      apply cuts_mono
      intro i hi
      apply b.increasing i (by omega)
      right
      unfold k at hi
      omega
    have d : cuts t (fun i => r (k+1+i)) (w.n-k) ≤ 1 := by
      apply cuts_anti
      intro i hi
      rw [← Nat.add_assoc]
      apply b.decreasing hj (k+1+i) (by omega)
      unfold k
      omega
    rw [show length w = k+1+(w.n-k) by simp only [length,hj,Bool.toNat_true]; omega,cuts_split]
    have := cuts_succ r t k
    omega

theorem bound (t : ℕ) : loss t r (length w) ≤ 6*D := by
  refine (loss_le (d := 2*D) fun i hi => (charge_le _ _ _).trans (b.step i hi)).trans ?_
  exact (Nat.mul_le_mul_left _ (b.count t)).trans_eq (by ring)

end BandPath

#print axioms BandPath.count
#print axioms BandPath.bound

end Cut.Join.Grid.Width
