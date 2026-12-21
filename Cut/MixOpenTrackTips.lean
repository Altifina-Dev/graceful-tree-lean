import Cut.MixOpenTrackSeat

/-!
The extra vertex at the end of each early path is free. Its
unique assigned neighbor is the last ordinary odd position.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H : Finset T.V} {p q : T.V → ℤ}
    {L G D t y M : ℕ} {z w a b : ℕ → T.V} {E : Finset Scan.Pair} {r : ℕ → ℕ}

noncomputable def forestP (T : Tree) (H : Finset T.V) (p : T.V → ℤ) (X : ℕ)
    (E : Finset Scan.Pair) (r : ℕ → ℕ) (a b : ℕ → T.V) :=
  (forestL T H p X).image a ∪ (forestR X E r).image b

def lastR (L : ℕ) (r : ℕ → ℕ) (i : ℕ) := r (endAt L i)

namespace ScanRows
variable (v : ScanRows T H p L t z w E r a b)
    (c : Tracks T H L G D t z) (s : Scanned T L G t y z E r)
    (e : Twigs T L t z w)
include v c s e

theorem unused {i : ℕ} (hi : i < t) :
    tip T z L i ∉ forestP T H p (L*t) E r a b := by
  intro m
  rcases mem_union.mp m with u|u
  · rcases v.left_shape u with h|⟨j,hj,g⟩
    · exact (c.sites hi le_rfl).1 h
    obtain ⟨p,q⟩ := split_index hj c.big
    have := c.distinct p (by omega : 2*(j%L) ≤ 2*L) hi le_rfl g
    omega
  rcases v.right_shape s u with ⟨j,hj,g⟩|⟨j,hj,g⟩
  · obtain ⟨p,q⟩ := split_index hj c.big
    have := c.distinct p (by omega : 2*(j%L)+1 ≤ 2*L) hi le_rfl g
    omega
  exact e.distinct c hj hi le_rfl g

theorem single {i : ℕ} (hi : i < t) (x) (hx : x ∈ forestP T H p (L*t) E r a b)
    (edge : T.G.Adj (tip T z L i) x) : x = oddAt T z L (endAt L i) := by
  rcases mem_union.mp hx with u|u
  · rcases v.left_shape u with h|⟨j,hj,rfl⟩
    · exact ((c.sites hi le_rfl).2 _ h edge.symm).elim
    obtain ⟨p,q⟩ := split_index hj c.big
    have same := (c.adjacent hi le_rfl p (by omega : 2*(j%L) ≤ 2*L)).mp edge
    unfold beside at same
    omega
  rcases v.right_shape s u with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩
  · exact congrArg (oddAt T z L) ((c.at_tip hi hj).mp edge)
  have g := (e.touching c hj hi le_rfl).mp edge.symm
  obtain ⟨p,q⟩ := split_index (mem_range.mp (mem_filter.mp hj).1) c.big
  have := c.distinct p (by omega : 2*(j%L) ≤ 2*L) hi le_rfl g
  omega

theorem free (coord : Coords T (L*t) (L*t+y) M (forestL T H p (L*t))
    (forestR (L*t) E r) a b q) :
    Free T (forestP T H p (L*t) E r a b) q (L*t) (L*t+y) M
      (range (t/10)) (tip T z L) (lastR L r) := by
  have low (i) (hi : i ∈ range (t/10)) : i < t := by
    have := mem_range.mp hi
    omega
  have inside (i) (hi : i ∈ range (t/10)) := endAt_bound c.big (low i hi)
  refine ⟨?_,?_,?_,fun i hi => v.unused c s e (low i hi),?_,?_⟩
  · intro i hi j hj eq
    exact c.tip_inj (mem_range.mpr (low _ hi)) (mem_range.mpr (low _ hj)) eq
  · intro i hi j hj eq
    have r := s.inj (mem_range.mpr (inside i hi)) (mem_range.mpr (inside j hj)) eq
    unfold endAt at r
    have := c.big
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) (Nat.add_right_cancel r)
  · intro i hi
    have := mem_range.mp hi
    have big := c.big
    have cap := Nat.mul_le_mul_left L (show 10*(i+1) ≤ t by omega)
    rw [Nat.mul_left_comm,Nat.mul_succ] at cap
    have past := s.old _ (inside _ hi)
    have := s.skips
    have := s.limits big
    have := s.ahead
    unfold lastR endAt
    unfold endAt at past
    omega
  · intro i hi j hj edge
    have same := (c.adjacent (low i hi) le_rfl (low j hj) le_rfl).mp edge
    unfold beside at same
    omega
  intro i hi
  let k := endAt L i
  have m : r k ∈ forestR (L*t) E r :=
    mem_union_left _ (mem_image_of_mem r (mem_range.mpr (inside i hi)))
  have eq := v.odd _ (inside i hi)
  refine ⟨b (r k),mem_union_right _ (mem_image_of_mem b m),?_,coord.right _ m,?_⟩
  · rw [show b (r k) = _ from eq]
    exact (c.at_tip (low i hi) (inside i hi)).mpr rfl
  exact fun _ hx edge => (v.single c s e (low i hi) _ hx edge).trans eq.symm

end ScanRows

#print axioms ScanRows.free

end Cut.MixOpen
