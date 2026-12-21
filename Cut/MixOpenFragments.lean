import Cut.MixOpenCopies

/-!
Pack disjoint fixed-width fragments into long degree-two runs.
The unused tail of each run costs less than one fragment.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

structure Fragments (T : Tree) (n k : ℕ) (w : ℕ → ℕ → T.V) : Prop where
  free : ∀ i ≤ n, ∀ j < k, w i j ∈ T.lane \ fence T
  unique : ∀ i ≤ n, ∀ j < k, ∀ x ≤ n, ∀ y < k, w i j = w x y → i = x ∧ j = y
  line : ∀ i ≤ n, ∀ j, 0 < j → j+1 < k → ∀ v, T.G.Adj (w i j) v ↔
    v = w i (j-1) ∨ v = w i (j+1)

noncomputable def chunks (T : Tree) (k : ℕ) :=
  T.sites.sigma (fun x => range (T.run x / k))

variable {T : Tree} {k n : ℕ} {w : ℕ → ℕ → T.V}

theorem chunks_count (wide : 2 ≤ k) (enough : k*(n+1+T.sites.card) ≤ T.lane.card) :
    n+1 ≤ (chunks T k).card := by
  have pos : 0 < k := by omega
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [chunks,card_sigma]
  simp only [card_range]
  have upper : T.lane.card ≤ ∑ x ∈ T.sites, (k*(T.run x / k)+k) := by
    rw [← T.strip_total]
    apply sum_le_sum
    intro x _
    have := Nat.mod_add_div (T.run x) k
    have := Nat.mod_lt (T.run x) pos
    omega
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,Nat.mul_comm T.sites.card k] at upper
  rw [Nat.mul_add] at enough
  omega

theorem fragments (wide : 2 ≤ k) (enough : k*(n+1+T.sites.card) ≤ T.lane.card) :
    ∃ w, Fragments T n k w := by
  obtain ⟨f,o⟩ := ordered (chunks T k) (fun _ => 0) ⟨T.R.root,0⟩
  let a (i) := (f i).fst
  let b (i) := (f i).snd
  let w (i j) := T.up (a i) (k*b i + j + 1)
  have size := chunks_count wide enough
  have info (i) (hi : i ≤ n) : a i ∈ T.sites ∧ k*b i + k ≤ T.run (a i) := by
    obtain ⟨m,h⟩ := mem_sigma.mp (o.mem (show i < (chunks T k).card by omega))
    have low : b i+1 ≤ T.run (a i) / k := mem_range.mp h
    have e := (Nat.mul_le_mul_left k low).trans (Nat.mul_div_le _ _)
    rw [Nat.mul_succ] at e
    exact ⟨m,e⟩
  refine ⟨w,?_,?_,?_⟩
  · intro i hi j hj
    have := (info i hi).2
    exact mem_sdiff.mpr ⟨T.active _ _ (by omega),long_free (by omega) (by omega)⟩
  · intro i hi j hj x hx y hy e
    obtain ⟨l,m⟩ := info i hi
    obtain ⟨r,p⟩ := info x hx
    obtain ⟨same,eq⟩ := T.unique_run l r (show k*b i+j+1 ≤ T.run (a i) by omega)
      (show k*b x+y+1 ≤ T.run (a x) by omega) e
    have cmp : b i = b x := by
      rcases lt_trichotomy (b i) (b x) with t|t|t
      · have := Nat.mul_le_mul_left k (show b i+1 ≤ b x from t)
        rw [Nat.mul_succ] at this
        omega
      · exact t
      have := Nat.mul_le_mul_left k (show b x+1 ≤ b i from t)
      rw [Nat.mul_succ] at this
      omega
    have ids : f i = f x := Sigma.ext same (heq_of_eq cmp)
    have ii : i = x := o.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) ids
    subst x
    exact ⟨rfl,by omega⟩
  intro i hi j pos end_ v
  have := (info i hi).2
  unfold w
  rw [T.internal (k*b i+j) (by omega),show k*b i + (j-1) + 1 = k*b i+j by omega,
    show k*b i + (j+1) + 1 = k*b i+j+2 by omega]

theorem Fragments.edge (z : Fragments T n k w) {i j x y : ℕ}
    (hi : i ≤ n) (pos : 0 < j) (end_ : j+1 < k) (hx : x ≤ n) (hy : y < k) :
    T.G.Adj (w i j) (w x y) ↔ i = x ∧ (j+1 = y ∨ y+1 = j) := by
  rw [z.line i hi j pos end_]
  constructor
  · rintro (e|e)
    · obtain ⟨a,b⟩ := z.unique i hi (j-1) (by omega) x hx y hy e.symm
      exact ⟨a,by omega⟩
    obtain ⟨a,b⟩ := z.unique i hi (j+1) end_ x hx y hy e.symm
    exact ⟨a,.inl b⟩
  rintro ⟨rfl,h|h⟩
  · exact .inr (h ▸ rfl)
  exact .inl (congrArg (w _) (by omega))

#print axioms fragments
#print axioms Fragments.edge

end Cut.MixOpen
