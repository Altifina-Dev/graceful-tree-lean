import Cut.MixSupplyAsymptotic

/-!
Select a cutoff tending to infinity slowly enough for a countable
family of eventual assertions. The same selection gives the degree
tail approximation without introducing real limits.
-/

namespace Cut.MixSupply
open Filter Finset

theorem finite_eventually (p : ℕ → ℕ → Prop) (n : ℕ)
    (h : ∀ d ≤ n, ∀ᶠ i in U, p d i) : ∀ᶠ i in U, ∀ d ≤ n, p d i := by
  have g : ∀ᶠ i in U, ∀ d ∈ range (n+1), p d i :=
    (eventually_all_finset _).mpr (fun d hd => h d (Nat.le_of_lt_succ (mem_range.mp hd)))
  exact g.mono (fun _ z d hd => z d (mem_range.mpr (Nat.lt_succ_of_le hd)))

theorem diagonal (p : ℕ → ℕ → Prop) (h : ∀ d, ∀ᶠ i in U, p d i) :
    ∃ f : ℕ → ℕ, Grows f ∧ ∀ᶠ i in U, ∀ d ≤ f i, p d i := by
  classical
  let good (i n : ℕ) := ∀ d ≤ n, p d i
  have valid (n : ℕ) : ∀ᶠ i in U, good i n :=
    finite_eventually p n (fun d _ => h d)
  refine ⟨fun i => Nat.findGreatest (good i) i,?_,?_⟩
  · intro d
    exact ((eventually_ge d).and (valid d)).mono (fun _ z => Nat.le_findGreatest z.1 z.2)
  exact (valid 0).mono (fun i z => Nat.findGreatest_spec (Nat.zero_le i) z)

theorem pick {A : ℕ → Type*} [∀ i, Nonempty (A i)] (p : ∀ i, A i → Prop)
    (h : ∀ᶠ i in U, ∃ a, p i a) : ∃ f : ∀ i, A i, ∀ᶠ i in U, p i (f i) :=
  ⟨fun i => Classical.epsilon (p i),h.mono (fun _ z => Classical.epsilon_spec z)⟩

variable {N x : ℕ → ℕ}

theorem Tiny.slow (a : Tiny N x) : ∃ f : ℕ → ℕ, Grows f ∧ Tiny N (fun i => f i*x i) := by
  obtain ⟨f,g,ok⟩ := diagonal (fun d i => d*d*x i < N i) (fun d => a (d*d))
  refine ⟨f,g,?_⟩
  intro d
  refine ((g d).and ok).mono ?_
  intro i h
  rw [← Nat.mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.1)) (h.2 _ le_rfl)

theorem fixed_cut (b : ℕ → ℕ → ℕ)
    (linear : ∀ f : ℕ → ℕ, Grows f → Linear N (fun i => b (f i) i)) :
    ∃ d, Linear N (b d) := by
  by_contra! h
  have tiny (d) := (tiny_or_linear N (b d)).resolve_right (h d)
  obtain ⟨f,g,ok⟩ := diagonal (fun d i => d*b d i < N i) (fun d => tiny d d)
  apply (linear f g).not_tiny
  intro d
  exact ((g d).and ok).mono (fun _ z =>
    lt_of_le_of_lt (Nat.mul_le_mul_right _ z.1) (z.2 _ le_rfl))

theorem stabilize (tail : ℕ → ℕ → ℕ) (pos : Grows N)
    (bound : ∀ i, tail 0 i ≤ 2*N i) (a : ℕ) :
    ∃ D, ∀ e, ∀ᶠ i in U, a*tail D i < a*tail e i + N i := by
  classical
  let better (k : ℕ) := ∃ D, ∀ᶠ i in U, a*tail D i < k*N i
  have some : ∃ k, better k := by
    refine ⟨a*2+1,0,(pos 1).mono ?_⟩
    intro i hi
    have := Nat.mul_le_mul_left a (bound i)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  let k := Nat.find some
  obtain ⟨D,h⟩ := Nat.find_spec some
  change ∀ᶠ i in U, a*tail D i < k*N i at h
  have nz : 0 < k := by
    obtain ⟨i,hi⟩ := h.exists
    exact Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hi)
  refine ⟨D,?_⟩
  intro e
  have lower : ∀ᶠ i in U, ¬ a*tail e i < (k-1)*N i := by
    apply (decide_eventually _).resolve_left
    intro b
    have le : k ≤ k-1 := Nat.find_min' some ⟨e,b⟩
    omega
  refine (h.and lower).mono ?_
  intro i hi
  have eq : k*N i = (k-1)*N i + N i := by
    rw [← Nat.succ_mul,show (k-1).succ = k by omega]
  omega

theorem tail_cutoff (tail : ℕ → ℕ → ℕ) (pos : Grows N)
    (bound : ∀ i, tail 0 i ≤ 2*N i) :
    ∃ f : ℕ → ℕ, Grows f ∧
      ∀ a : ℕ, ∃ D, ∀ᶠ i in U, a*tail D i < a*tail (f i) i + N i := by
  choose D ok using stabilize tail pos bound
  let p (d i : ℕ) := ∀ a ≤ d, a*tail (D a) i < a*tail d i + N i
  have good (d : ℕ) : ∀ᶠ i in U, p d i :=
    finite_eventually (fun a i => a*tail (D a) i < a*tail d i + N i) d
      (fun a _ => ok a d)
  obtain ⟨f,g,all⟩ := diagonal p good
  refine ⟨f,g,?_⟩
  intro a
  exact ⟨D a,((g a).and all).mono fun _ z => z.2 _ le_rfl _ z.1⟩

#print axioms diagonal
#print axioms Tiny.slow
#print axioms fixed_cut
#print axioms tail_cutoff

end Cut.MixSupply
