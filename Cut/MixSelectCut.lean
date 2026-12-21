import Cut.MixOpenPriority
import Cut.MixSupplyHubs

/-!
Grouping needs a bounded site label. The largest ungrouped site
may have to be much smaller after that bound is chosen. Apply
the degree tail argument to the relative contact counts.
-/

namespace Cut.MixSelect
open MixSupply MixOpen Finset Filter
open scoped Classical
noncomputable section

variable {V : Type*}

def listed (A : Finset V) (w : V → ℕ) (n D : ℕ) :=
  A.filter (fun v => n ≤ D*w v)

def drop (A : Finset V) (w : V → ℕ) (n D b : ℕ) :=
  (A.filter (fun v => D*w v < n)).filter (fun v => n ≤ b*w v)

theorem listed_size {A : Finset V} {w : V → ℕ} {n : ℕ}
    (pos : 0 < n) (bound : ∑ v ∈ A, w v ≤ 2*n) (D : ℕ) :
    (listed A w n D).card ≤ 2*D := by
  let s := listed A w n D
  have cmp : ∑ _v ∈ s, n ≤ ∑ v ∈ s, D*w v :=
    sum_le_sum fun _ m => (mem_filter.mp m).2
  rw [sum_const,smul_eq_mul,← mul_sum] at cmp
  have size := (sum_le_sum_of_subset (show s ⊆ A from filter_subset _ _)).trans bound
  exact Nat.le_of_mul_le_mul_right ((cmp.trans (Nat.mul_le_mul_left D size)).trans_eq
    (by ring : D*(2*n) = 2*D*n)) pos

theorem listed_early {A : Finset V} {w c : V → ℕ} {n D L : ℕ} {p : V → ℤ}
    (pos : 0 < n) (bound : ∑ v ∈ A, w v ≤ 2*n)
    (small : ∀ v ∈ A, c v ≤ w v) (early : Priority A w L p)
    {x : V} (hx : x ∈ listed A c n D) : p x ≤ cap L (2*D) := by
  obtain ⟨a,b⟩ := mem_filter.mp hx
  refine (early.upper _ a).trans (cap_mono _ ((card_le_card ?_).trans (listed_size pos bound D)))
  intro v hv
  obtain ⟨m,le⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨m,b.trans (Nat.mul_le_mul_left D ((small x a).trans le))⟩

theorem unlisted {A : Finset V} {c : V → ℕ} {n D b : ℕ}
    {x : V} (hx : x ∈ A) (a : x ∉ listed A c n D) (keep : x ∉ drop A c n D b) :
    b*c x < n :=
  lt_of_not_ge fun bad => keep (mem_filter.mpr
    ⟨mem_filter.mpr ⟨hx,lt_of_not_ge fun m => a (mem_filter.mpr ⟨hx,m⟩)⟩,bad⟩)

theorem cutoff {W : ℕ → Type*} (A : ∀ i, Finset (W i)) (c : ∀ i, W i → ℕ)
    {N : ℕ → ℕ} (big : Grows N) (bound : ∀ i, ∑ v ∈ A i, c i v ≤ 2*N i) (a : ℕ) :
    ∃ D : ℕ, ∀ b : ℕ, ∀ᶠ i in U,
      a*(∑ v ∈ drop (A i) (c i) (N i) D b, c i v) < N i := by
  let small (d i : ℕ) := (A i).filter (fun v => d*c i v < N i)
  let tail (d i : ℕ) := ∑ v ∈ small d i, c i v
  obtain ⟨D,h⟩ := stabilize tail big (fun i =>
    (sum_le_sum_of_subset (filter_subset _ _)).trans (bound i)) a
  refine ⟨D,fun b => ?_⟩
  let k := max D b
  refine (h k).mono ?_
  intro i e
  let t := drop (A i) (c i) (N i) D b
  have dis : Disjoint t (small k i) := by
    refine disjoint_left.mpr fun v m u => ?_
    have ge := (mem_filter.mp m).2.trans (Nat.mul_le_mul_right (c i v) (le_max_right D b))
    exact ge.not_gt (mem_filter.mp u).2
  have sub : t ∪ small k i ⊆ small D i := by
    refine union_subset (filter_subset _ _) ?_
    intro v hv
    obtain ⟨m,lt⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨m,lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_left D b)) lt⟩
  have add : (∑ v ∈ t, c i v) + tail k i ≤ tail D i := by
    unfold tail
    rw [← sum_union dis]
    exact sum_le_sum_of_subset sub
  have le := (Nat.mul_le_mul_left a add).trans_lt e
  rw [Nat.mul_add,Nat.add_comm (a * tail k i) (N i)] at le
  exact Nat.lt_of_add_lt_add_right le

#print axioms listed_early
#print axioms cutoff

end
end Cut.MixSelect
