import Cut.Balance

/-! A moving frame for the column swaps. All estimates are in integer
arithmetic. The scalar coordinates can be chosen independently, apart from
identifying the first and last perturbations. -/

namespace Cut.Rotation

open List

def frame (s : ℕ) (S : Pot) (z : ℕ → Pot) (i : ℕ) : Pot :=
  fun a => i * S a / s + z i a

def draft (F : ℕ → Pot) (i : ℕ) : Pot := fun a => F (i+1) a - F i a

def carry (F : ℕ → Pot) (e : Edge) (xs : List ℤ) (i : ℕ) :=
  read e (F i) - (xs.take i).sum

theorem read_draft (F : ℕ → Pot) (i : ℕ) (e : Edge) :
    read e (draft F i) = read e (F (i+1)) - read e (F i) := by
  simp only [draft,read,col]
  omega

theorem frame_ends {s : ℕ} (hs : 0 < s) {z : ℕ → Pot} (hz : z s = z 0)
    (S : Pot) (e : Edge) :
    read e (frame s S z s) - read e (frame s S z 0) = read e S := by
  have hn : (s:ℤ) ≠ 0 := by omega
  unfold frame read col
  simp only [Int.mul_ediv_cancel_left _ hn,hz,Nat.cast_zero,zero_mul,Int.zero_ediv]
  omega

theorem telescoping (F : ℕ → Pot) (e : Edge) (s : ℕ) :
    (((range s).map (draft F)).map (read e)).sum =
      read e (F s) - read e (F 0) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [range_succ,map_append,map_append,sum_append,ih]
    simp only [map_singleton,sum_singleton,read_draft]
    omega

variable {K : ℤ} {s : ℕ} {S : Pot} {z : ℕ → Pot}

theorem approx (hs : 0 < s) (hk : 10 ≤ K)
    (hz : ∀ i a, Within (K/10) (z i a)) (e : Edge) (i : ℕ) :
    Within (s*K*3) (10 * (s * read e (frame s S z i) - i * read e S)) := by
  have hp : (0:ℤ) < s := by omega
  have f (a : Point) :
      0 ≤ (i:ℤ)*S a - s*((i:ℤ)*S a/s) ∧ (i:ℤ)*S a - s*((i:ℤ)*S a/s) < s := by
    rw [← Int.emod_def]
    exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  have hz' (a : Point) : Within ((s:ℤ)*K) (10*s*z i a) := by
    have h := hz i a
    unfold Within at *
    have h₁ : -K ≤ 10*z i a := by omega
    have h₂ : 10*z i a ≤ K := by omega
    constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ hp.le,
      mul_le_mul_of_nonneg_left h₂ hp.le]
  obtain ⟨ha,hb⟩ := f e.1
  obtain ⟨hc,hd⟩ := f e.2
  obtain ⟨he,hf⟩ := hz' e.1
  obtain ⟨hg,hh⟩ := hz' e.2
  have hi := mul_le_mul_of_nonneg_left hk hp.le
  unfold Within read col frame
  constructor <;> linarith

theorem carry_bound (hs : 0 < s) (hk : 10 ≤ K)
    (hz : ∀ i a, Within (K/10) (z i a)) (e : Edge) (xs : List ℤ) (i : ℕ)
    (he : Within (2 * s * K) (s * (xs.take i).sum - i * read e S)) :
    Within (3*K) (carry (frame s S z) e xs i) := by
  have hp : (0:ℤ) < s := by omega
  obtain ⟨ha,hb⟩ := approx (S := S) hs hk hz e i
  obtain ⟨hc,hd⟩ := he
  unfold Within carry
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith [mul_pos hp (by omega : 0 < K)]

theorem draft_bound (hs : 0 < s) (hk : 10 ≤ K)
    (hz : ∀ i a, Within (K/10) (z i a)) (e : Edge) (i : ℕ)
    (he : Within (s * K) (read e S)) :
    Within (2*K) (read e (draft (frame s S z) i)) := by
  have hp : (0:ℤ) < s := by omega
  obtain ⟨ha,hb⟩ := approx (S := S) hs hk hz e i
  obtain ⟨hc,hd⟩ := approx (S := S) hs hk hz e (i+1)
  obtain ⟨hf,hg⟩ := he
  rw [read_draft]
  push_cast at hc hd
  unfold Within
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith [mul_pos hp (by omega : 0 < K)]

end Cut.Rotation

#print axioms Cut.Rotation.carry_bound
#print axioms Cut.Rotation.draft_bound
