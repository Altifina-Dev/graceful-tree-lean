import Cut.MixOpenBranches

/-!
Decode the row indices of ordinary path vertices. A path break
removes exactly the edge that would cross the multiple of L.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H : Finset T.V} {L G D t : ℕ} {z : ℕ → T.V}

def tip (T : Tree) (z : ℕ → T.V) (L i : ℕ) := dot T z i (2*L)

def endAt (L i : ℕ) := L*i+(L-1)

theorem index_equal {x y : ℕ} (a : x/L = y/L) (b : x%L = y%L) : x = y := by
  have cmp := Nat.mod_add_div x L
  rw [a,b,Nat.mod_add_div] at cmp
  exact cmp.symm

theorem index_next {x y : ℕ} (a : x/L = y/L) (b : x%L = y%L+1) : x = y+1 := by
  have eq := Nat.mod_add_div x L
  rw [a,b] at eq
  have := Nat.mod_add_div y L
  omega

theorem endAt_bound (large : 1024 ≤ L) {i : ℕ} (hi : i < t) : endAt L i < L*t := by
  have le := Nat.mul_le_mul_left L (show i+1 ≤ t from hi)
  rw [Nat.mul_succ] at le
  unfold endAt
  omega

namespace Tracks
variable (a : Tracks T H L G D t z) {x y i j : ℕ}
include a

theorem even_inj : Set.InjOn (evenAt T z L) (range (L*t)) := by
  intro x hx y hy eq
  obtain ⟨i,p⟩ := split_index (mem_range.mp hx) a.big
  obtain ⟨j,q⟩ := split_index (mem_range.mp hy) a.big
  obtain ⟨e,h⟩ := a.distinct i (by omega : 2*(x%L) ≤ 2*L) j (by omega : 2*(y%L) ≤ 2*L) eq
  exact index_equal e (by omega)

theorem odd_inj : Set.InjOn (oddAt T z L) (range (L*t)) := by
  intro x hx y hy eq
  obtain ⟨i,p⟩ := split_index (mem_range.mp hx) a.big
  obtain ⟨j,q⟩ := split_index (mem_range.mp hy) a.big
  obtain ⟨e,h⟩ := a.distinct i (by omega : 2*(x%L)+1 ≤ 2*L) j (by omega : 2*(y%L)+1 ≤ 2*L) eq
  exact index_equal e (by omega)

theorem cross (hx : x < L*t) (hy : y < L*t) :
    T.G.Adj (evenAt T z L x) (oddAt T z L y) ↔
      x = y ∨ x = y+1 ∧ (y+1)%L ≠ 0 := by
  obtain ⟨i,p⟩ := split_index hx a.big
  obtain ⟨j,q⟩ := split_index hy a.big
  have large := a.big
  rw [evenAt,oddAt,a.adjacent i (by omega) j (by omega),beside]
  constructor
  · rintro ⟨e,h|h⟩
    · exact .inl (index_equal e (by omega))
    have same := index_next e (by omega)
    exact .inr ⟨same,by rw [← same]; omega⟩
  rintro (rfl|⟨rfl,ne⟩)
  · exact ⟨rfl,.inl rfl⟩
  have w : y+1 = L*(y/L)+(y%L+1) := by have := Nat.mod_add_div y L; omega
  have low : y%L+1 < L := by
    by_contra! h
    rw [w,show y%L+1 = L by omega,Nat.mul_add_mod,Nat.mod_self] at ne
    contradiction
  obtain ⟨e,g⟩ := computed (i := y/L) low
  rw [w,e,g]
  omega

theorem at_tip (hi : i < t) (hx : x < L*t) :
    T.G.Adj (tip T z L i) (oddAt T z L x) ↔ x = endAt L i := by
  obtain ⟨j,q⟩ := split_index hx a.big
  have large := a.big
  rw [tip,oddAt,a.adjacent hi le_rfl j (by omega),beside]
  constructor
  · rintro ⟨e,b⟩
    have := Nat.mod_add_div x L
    rw [← e] at this
    unfold endAt
    omega
  intro e
  obtain ⟨r,l⟩ := computed (i := i) (by omega : L-1 < L)
  rw [e,endAt,r,l]
  omega

theorem tip_inj : Set.InjOn (tip T z L) (range t) := by
  intro i hi j hj e
  exact (a.distinct (mem_range.mp hi) le_rfl (mem_range.mp hj) le_rfl e).1

theorem sites {i k : ℕ} (hi : i < t) (hk : k ≤ 2*L) :
    dot T z i k ∉ H ∧ ∀ v ∈ H, ¬ T.G.Adj v (dot T z i k) := by
  have clear := a.clear hi hk
  exact ⟨clear.here.1,fun v hv e =>
    (clear _ ((Tree.Reach.one e.symm).extend (by decide))).1 hv⟩

end Tracks

#print axioms Tracks.cross
#print axioms Tracks.at_tip

end Cut.MixOpen
