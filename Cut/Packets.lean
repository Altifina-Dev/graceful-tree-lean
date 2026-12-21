import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! Section 8. Assign the packets in order. All values in this file are
measured in pairs of edges after the incidences have received their credits. -/

namespace Cut.Packets

def total (a : ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range n, a i

@[simp] theorem zero (a : ℕ → ℕ) : total a 0 = 0 := by simp [total]

theorem step (a : ℕ → ℕ) (n : ℕ) : total a (n+1) = total a n + a n :=
  Finset.sum_range_succ _ _

theorem mono (a : ℕ → ℕ) : Monotone (total a) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [step]
  omega

theorem growth {b : ℕ → ℕ} {t H : ℕ} (hb : ∀ i < t, b i ≤ H)
    {i j : ℕ} (h : i ≤ j) (h' : j ≤ t) :
    total b j ≤ total b i + H * (j-i) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have h₁ := ih (by omega)
    rw [step, show j + 1 - i = (j - i) + 1 by omega, Nat.mul_succ]
    have := hb j (by omega)
    omega

/-- A boundary is the largest affordable packet prefix. -/
def Boundary (b : ℕ → ℕ) (t target j : ℕ) : Prop :=
  j ≤ t ∧ total b j ≤ target ∧ (j < t → target < total b (j+1))

theorem boundary_exists (b : ℕ → ℕ) (t target : ℕ) :
    ∃ j, Boundary b t target j := by
  induction t with
  | zero => exact ⟨0, le_rfl, by simp, by omega⟩
  | succ t ih =>
    by_cases h : total b (t+1) ≤ target
    · exact ⟨_, le_rfl, h, by omega⟩
    obtain ⟨j,hj,h0,h1⟩ := ih
    refine ⟨j, by omega, h0, fun _ => ?_⟩
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact h1 hj
    · omega

theorem Boundary.greatest {b : ℕ → ℕ} {t target i j : ℕ}
    (hi : Boundary b t target i) (hj : j ≤ t) (ha : total b j ≤ target) :
    j ≤ i := by
  by_contra h
  have := hi.2.2 (by omega)
  have := (mono b (show i + 1 ≤ j by omega)).trans ha
  omega

/-- The j-values split all packets among the connections. At boundary i,
send d i pairs from the next connection to its predecessor. -/
structure Plan (a b : ℕ → ℕ) (s t H M : ℕ) (j d : ℕ → ℕ) : Prop where
  starts : j 0 = 0
  finishes : j s = t
  startFree : d 0 = 0
  endFree : d s = 0
  room : ∀ i < s, j i + M ≤ j (i+1)
  small : ∀ i ≤ s, d i < H
  exact_length : ∀ i < s, total b (j (i+1)) - total b (j i) + d (i+1) = a i + d i

theorem distribute {a b : ℕ → ℕ} {s t H M : ℕ} (hH : 0 < H)
    (ha : ∀ i < s, H * (M+1) ≤ a i) (hp : ∀ i < t, 0 < b i)
    (hb : ∀ i < t, b i ≤ H) (balance : total a s = total b t) :
    ∃ j d, Plan a b s t H M j d := by
  choose j hj using fun i => boundary_exists b t (total a i)
  let d := fun i => total a i - total b (j i)
  have he (i) : total b (j i) + d i = total a i :=
    Nat.add_sub_of_le (hj i).2.1
  have ht : j s = t :=
    le_antisymm (hj s).1 ((hj s).greatest le_rfl balance.ge)
  have hz : j 0 = 0 := by
    by_contra h
    have := (hj 0).1
    have h1 := (mono b (show 1 ≤ j 0 by omega)).trans (hj 0).2.1
    rw [step, zero, zero] at h1
    have := hp 0 (by omega)
    omega
  have hjm : Monotone j :=
    fun i k hik => (hj k).greatest (hj i).1 ((hj i).2.1.trans (mono a hik))
  have small (i : ℕ) (hi : i ≤ s) : d i < H := by
    have h := he i
    rcases lt_or_eq_of_le (hj i).1 with hlt | ht'
    · have h1 := (hj i).2.2 hlt
      rw [step] at h1
      have := hb _ hlt
      omega
    · have h1 := mono a hi
      rw [ht'] at h
      omega
  refine ⟨j,d,hz,ht,by simp [d,hz],by simp [d,ht,balance],?_,small,?_⟩
  · intro i hi
    have h₁ := growth hb (hjm (show i ≤ i+1 by omega)) (hj (i+1)).1
    have h₂ := ha i hi
    rw [Nat.mul_succ] at h₂
    have h₃ := he (i+1)
    rw [step] at h₃
    have h₄ := small (i+1) hi
    have h₅ := he i
    by_contra h
    have h₆ := Nat.mul_le_mul_left H (show j (i+1) - j i ≤ M by omega)
    omega
  · intro i _
    have h₁ := he (i+1)
    rw [step] at h₁
    have h₂ := he i
    have := mono b (hjm (show i ≤ i+1 by omega))
    omega

/-- In a given round use the first indicated number of the M private ends.
This formula also works at the two external boundaries, where d = 0. -/
def sends (d M i : ℕ) := min M (d - i*M)

theorem sends_le (d M i : ℕ) : sends d M i ≤ M := min_le_left _ _

theorem sent (d M r : ℕ) : total (sends d M) r = min d (r*M) := by
  induction r with
  | zero => simp
  | succ i ih =>
    rw [step, ih, Nat.succ_mul]
    unfold sends
    omega

theorem all_sent {a b j d : ℕ → ℕ} {s t H M R : ℕ} (plan : Plan a b s t H M j d)
    (enough : H ≤ R*M) (i : ℕ) (hi : i < s) :
    total b (j (i+1)) - total b (j i) + total (sends (d (i+1)) M) R =
      a i + total (sends (d i) M) R := by
  rw [sent, sent, min_eq_left ((plan.small _ hi).le.trans enough),
    min_eq_left ((plan.small _ hi.le).le.trans enough)]
  exact plan.exact_length i hi

end Cut.Packets

#print axioms Cut.Packets.distribute
#print axioms Cut.Packets.all_sent
