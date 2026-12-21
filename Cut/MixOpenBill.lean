import Cut.MixOpenSpur

/-!
Right depths of the form Li plus a small shift pay for replacements
on the degree-two runs. The new left depths are odd. Distinct groups
of four give disjoint intervals, and each group uses four different
residues modulo eight.
-/

namespace Cut.MixOpen
open Finset
open scoped Classical

def extent (L S : ℕ) := S / (10*L)

def indices (L S : ℕ) := Icc 1 (extent L S)

structure Scale (L X S D : ℕ) (u : ℕ → ℕ) : Prop extends Prefix X S D u where
  big : 1024 ≤ L
  even : 2 ∣ L
  origin : 2 ∣ X
  slow : 100000*L ≤ D
  room : 100000*L ≤ S
  grid : ∀ i < S, 8 ∣ u i

def bill (L X : ℕ) (u : ℕ → ℕ) (i : ℕ) :=
  plan X u (spur L i) - spur L (back i)

variable {L X S D i j : ℕ} {u : ℕ → ℕ}

theorem extent_le (L S : ℕ) : 10*L*extent L S ≤ S := Nat.mul_div_le _ _

theorem Scale.head (s : Scale L X S D u) (hi : i ∈ indices L S) :
    2*X ≤ spur L i ∧ 5*spur L i < S := by
  obtain ⟨a,b⟩ := mem_Icc.mp hi
  have cmp := (Nat.mul_le_mul_left (10*L) b).trans (extent_le L S)
  rw [Nat.mul_assoc] at cmp
  have low := Nat.mul_le_mul_left L a
  rw [Nat.mul_one] at low
  have := s.big
  have := s.room
  have := s.start
  have := spur_bounds L i
  omega

theorem Scale.read (s : Scale L X S D u) (hi : i ∈ indices L S) :
    9 ≤ bill L X u i ∧
      bill L X u i + spur L (back i) = plan X u (spur L i) := by
  have a : 0 < i := (mem_Icc.mp hi).1
  have := leap (show 16 ≤ L from le_trans (by decide) s.big) (back_lt a)
  unfold bill plan
  omega

theorem Scale.odd (s : Scale L X S D u) (hi : i ∈ indices L S) :
    bill L X u i % 2 = 1 := by
  have a : 0 < i := (mem_Icc.mp hi).1
  have := spur_parity s.even a
  have e := (s.read hi).2
  have b := s.head hi
  have := s.grid (spur L i-2*X) (by omega)
  have := s.origin
  unfold plan at e
  omega

def block (i : ℕ) := i-back i

theorem Scale.identity (s : Scale L X S D u) (hi : i ∈ indices L S) :
    bill L X u i + shift (back i) =
      L*block i + X + u (spur L i - 2*X) + shift i := by
  have h := (s.read hi).2
  rw [plan,show spur L (back i) = L*back i + shift (back i) from rfl] at h
  have eq : spur L i = L*block i + L*back i + shift i := by
    rw [← Nat.mul_add,block,Nat.sub_add_cancel (back_lt (mem_Icc.mp hi).1).le]
    exact rfl
  omega

theorem Scale.low (s : Scale L X S D u) (hi : i ∈ indices L S) :
    20*bill L X u i < S := by
  have b := s.head hi
  have d := s.small (spur L i - 2*X) (by omega)
  have := s.big
  have := s.slow
  have := s.room
  have := s.start
  have q := (Nat.mul_le_mul_right _ (show 1000 ≤ D by omega)).trans d
  have cmp := (Nat.mul_le_mul_left (10*L) (mem_Icc.mp hi).2).trans (extent_le L S)
  rw [Nat.mul_assoc] at cmp
  have t := Nat.mul_le_mul_left L (show 4*block i ≤ i+3 by unfold block back; omega)
  rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_comm L 3] at t
  have := s.identity hi
  have := shift_bound i
  omega

theorem Scale.spacing (s : Scale L X S D u) (hi : i ∈ indices L S) (hj : j ∈ indices L S)
    (e : i < j) : bill L X u i + L*(block j - block i) ≤ bill L X u j + 14 := by
  have big := s.big
  have a := leap (by omega : 16 ≤ L) e
  have := s.head hj
  have := s.grow (spur L i - 2*X) (spur L j - 2*X) (by omega) (by omega)
  have := s.identity hi
  have := s.identity hj
  have := shift_bound i
  have := shift_bound (back j)
  have cmp : block i ≤ block j := by unfold block back; omega
  have eq := congrArg (L*·) (Nat.sub_add_cancel cmp)
  dsimp only at eq
  rw [Nat.mul_add] at eq
  omega

theorem Scale.distinct (s : Scale L X S D u) :
    Set.InjOn (bill L X u) (indices L S) := by
  suffices avoid : ∀ i ∈ indices L S, ∀ j ∈ indices L S, i < j →
      bill L X u i ≠ bill L X u j by
    intro i hi j hj e
    rcases lt_trichotomy i j with l|l|l
    · exact (avoid i hi j hj l e).elim
    · exact l
    exact (avoid j hj i hi l e.symm).elim
  intro i hi j hj e eq
  have cmp : block i ≤ block j := by unfold block back; omega
  have same : block i = block j := by
    by_contra no
    have low := Nat.mul_le_mul_left L (show 1 ≤ block j-block i by omega)
    rw [Nat.mul_one] at low
    have := s.spacing hi hj e
    have := s.big
    omega
  have f := s.identity hi
  rw [same,eq] at f
  have := s.identity hj
  have := shift_step (show 0 < i from (mem_Icc.mp hi).1)
  have := shift_step (show 0 < j from (mem_Icc.mp hj).1)
  have := s.head hi
  have := s.head hj
  have := s.grid (spur L i-2*X) (by omega)
  have := s.grid (spur L j-2*X) (by omega)
  have sep : i%4 ≠ j%4 := by unfold block back at same; omega
  omega

#print axioms Scale.distinct
#print axioms Scale.low
#print axioms Scale.spacing

end Cut.MixOpen
