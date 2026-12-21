import Cut.MixOpenGapFill

/-!
Select free neighbors at the indicated right depths. For a given
deficit j, deleting all fixed hits only costs the number of large
left labels. No upper bound on the number of short bills is needed.
-/

namespace Cut.MixOpen
open Finset
open scoped Classical

variable {L X S D i j : ℕ} {u : ℕ → ℕ}

def lending (L S : ℕ) := (range (extent L S / 3)).image (fun n => 3*n+1)

theorem lend_size (L S : ℕ) : (lending L S).card = extent L S / 3 := by
  rw [lending,card_image_of_injective _ (by intro i j e; dsimp at e; omega),card_range]

theorem lend_good (h : i ∈ lending L S) : i ∈ indices L S ∧ i % 3 ≠ 0 := by
  obtain ⟨n,m,rfl⟩ := mem_image.mp h
  have := mem_range.mp m
  exact ⟨mem_Icc.mpr (by omega),by omega⟩

def takeAt (L X S j i : ℕ) := S + j - spur L i - X

theorem Scale.placeAt (s : Scale L X S D u) (h : i ∈ indices L S) :
    4*S < 5*(takeAt L X S j i + X) ∧ takeAt L X S j i + X + spur L i = S+j := by
  have := s.head h
  unfold takeAt
  omega

theorem Scale.distinctAt (s : Scale L X S D u) (j : ℕ) :
    Set.InjOn (takeAt L X S j) (lending L S) := by
  intro i hi k hk e
  have := (s.placeAt (j := j) (lend_good hi).1).2
  have := (s.placeAt (j := j) (lend_good hk).1).2
  have := s.big
  apply (spur_strict (by omega : 16 ≤ L)).injective
  omega

theorem Scale.room_left (s : Scale L X S D u) :
    S/(200*L) + 3*(S/(100000*L)) ≤ (lending L S).card := by
  rw [lend_size,extent,Nat.div_div_eq_div_mul]
  have := s.big
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 10*L*3)]
  let a := S/(200*L)
  let b := S/(100000*L)
  have x : 200*(L*a) ≤ S := by rw [← Nat.mul_assoc]; exact Nat.mul_div_le _ _
  have y : 100000*(L*b) ≤ S := by rw [← Nat.mul_assoc]; exact Nat.mul_div_le _ _
  rw [show (a+3*b)*(10*L*3) = 30*(L*a)+90*(L*b) by ring]
  omega

theorem Scale.loss (s : Scale L X S D u) :
    (gaps X S u).card ≤ S/(100000*L) := by
  have := s.big
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 100000*L),Nat.mul_comm]
  exact (Nat.mul_le_mul_right _ s.slow).trans s.total

theorem Scale.lend (s : Scale L X S D u) (f : ℕ → ℕ) {Z : Finset ℕ}
    (few : Z.card ≤ 2*(S/(100000*L))) (j : ℕ) :
    ∃ B : Finset ℕ, S/(200*L) ≤ B.card ∧ B ⊆ lending L S ∧
      ∀ i ∈ B, i ∉ (gaps X S u).image f ∧ takeAt L X S j i ∉ Z := by
  let A := lending L S
  let R := (gaps X S u).image f
  let P := A.filter (fun i => takeAt L X S j i ∈ Z)
  refine ⟨A \ (R ∪ P),?_,sdiff_subset,?_⟩
  · have a : R.card ≤ S/(100000*L) := card_image_le.trans s.loss
    have b : P.card ≤ Z.card := filtered _ _ _ (s.distinctAt j)
    have c := card_union_le R P
    have e : S/(200*L) + 3*(S/(100000*L)) ≤ A.card := s.room_left
    have := le_card_sdiff (R ∪ P) A
    omega
  intro i hi
  obtain ⟨hit,no⟩ := mem_sdiff.mp hi
  exact ⟨fun e => no (mem_union_left _ e),fun e =>
    no (mem_union_right _ (mem_filter.mpr ⟨hit,e⟩))⟩

#print axioms Scale.lend
#print axioms Scale.placeAt

end Cut.MixOpen
