import Cut.MixOpenBill

/-!
For a gap h choose opposite-parity pairs of spare indices among
the first h/(200L) pairs. The selected left depth is even and the
right depth is at most h/5. Distinct indices give distinct trials.
-/

namespace Cut.MixOpen
open Finset
open scoped Classical

def pool (L h : ℕ) := range (h/(200*L))

def left (L h i : ℕ) := h - spur L i

structure Choice (L X S h i : ℕ) : Prop where
  inside : i ∈ indices L S
  free : i%3 ≠ 0
  early : 5*spur L i ≤ h
  safe : X+4 < left L h i
  even : 2 ∣ left L h i
  avoids : ¬ L^3 ∣ left L h i - X

variable {L X S D h n : ℕ} {u : ℕ → ℕ}

theorem Scale.pair (s : Scale L X S D u) (g : h ∈ gaps X S u) (m : n ∈ pool L h) :
    spare L h n ∈ indices L S ∧ 5*spur L (spare L h n) ≤ h := by
  obtain ⟨le,low,_⟩ := s.gap g
  have := s.big
  have := s.slow
  have count := mem_range.mp m
  have x := (Nat.mul_le_mul_left (200*L) (Nat.succ_le_of_lt count)).trans (Nat.mul_div_le h _)
  rw [Nat.mul_succ,Nat.mul_assoc] at x
  obtain ⟨v,w,_⟩ := spare_shape L h n
  have y := Nat.mul_le_mul_left L w
  rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm L 2] at y
  have := spur_bounds L (spare L h n)
  refine ⟨mem_Icc.mpr ⟨by omega,?_⟩,by omega⟩
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 10*L)).mpr
  rw [Nat.mul_comm,Nat.mul_assoc]
  omega

theorem Scale.trials (s : Scale L X S D u) (g : h ∈ gaps X S u) :
    Set.InjOn (fun n => left L h (spare L h n)) (pool L h) := by
  intro i hi j hj e
  have := (s.pair g hi).2
  have := (s.pair g hj).2
  have := s.big
  apply spare_inj L h
  apply (spur_strict (by omega : 16 ≤ L)).injective
  change h - spur L (spare L h i) = h - spur L (spare L h j) at e
  omega

theorem Scale.pool_size (s : Scale L X S D u) (g : h ∈ gaps X S u) :
    2*(gaps X S u ∩ range h).card + (h/L^3 + 1) < (pool L h).card := by
  let z := 100000*L
  have big := s.big
  have pos : 0 < z := by unfold z; omega
  have cubic : z ≤ L^3 := by
    have low := Nat.pow_le_pow_left big 2
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (le_trans (by decide) low)
  obtain ⟨_,e,t⟩ := s.gap g
  have paired : (gaps X S u ∩ range h).card ≤ h/z := by
    rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]
    exact le_trans (Nat.mul_le_mul_right _ s.slow) t
  have loss : h/L^3 ≤ h/z := by
    rw [Nat.le_div_iff_mul_le pos]
    exact le_trans (Nat.mul_le_mul_left _ cubic) (Nat.div_mul_le_self _ _)
  have short : 4*(h/z+1) ≤ h/(200*L) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 200*L)]
    rw [show 4*(h/z+1)*(200*L) = 800*(L*(h/z)) + 800*L by ring]
    have w : 100000*(L*(h/z)) ≤ h := by rw [← Nat.mul_assoc]; exact Nat.mul_div_le _ _
    have := s.slow
    omega
  rw [pool,card_range]
  omega

theorem Scale.grid_hits (s : Scale L X S D u) (g : h ∈ gaps X S u) :
    ((pool L h).filter (fun n => L^3 ∣ left L h (spare L h n)-X)).card ≤ h/L^3 + 1 := by
  let f (n : ℕ) := left L h (spare L h n)
  let t (n : ℕ) := (f n - X)/L^3
  have large := s.big
  have ok (n) : t n ∈ range (h/L^3+1) := by
    have le : f n - X ≤ h := by unfold f left; omega
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right le))
  apply le_trans _ (card_range _).le
  apply card_le_card_of_injOn t (fun n _ => ok n)
  intro i hi j hj e
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨c,d⟩ := mem_filter.mp hj
  have eq : f i-X = f j-X := by
    change (f i-X)/L^3 = (f j-X)/L^3 at e
    have w := congrArg (· * L^3) e
    exact (Nat.div_mul_cancel b).symm.trans (w.trans (Nat.div_mul_cancel d))
  apply s.trials g a c
  have := (s.pair g a).2
  have := (s.pair g c).2
  have := (s.gap g).2.1
  have := s.slow
  have := s.start
  unfold f left at eq
  dsimp only [left]
  omega

#print axioms Scale.pool_size
#print axioms Scale.grid_hits

end Cut.MixOpen
