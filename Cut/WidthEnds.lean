import Cut.WidthScales

/-!
Lengths and terminal conditions for both schedules.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening.Prepare

variable {m K J B E h g N W Q t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    (d : I.Placement W Q)
variable {n R b : ℕ}


abbrev beginAt (I : Initial L p K J B E h g N) (s : Bool) :=
  first (if s then I.d else 0) (if s then I.l else h)

theorem outer_first (I : Initial L p K J B E h g N) :
    (beginAt I false).t = h*h ∧ (beginAt I false).w = h := by
  simp [beginAt,first]

include d in
theorem inner_near : I.k ≤ 2*q₀ I.d I.l ∧ q₀ I.d I.l ≤ 2*I.k := by
  have a := I.inner.near₁
  have b := I.inner.near₂
  have h₁ := Nat.mul_le_mul_right (q₀ I.d I.l-I.k) d.parameters.bands.large
  have h₂ := Nat.mul_le_mul_right (I.k-q₀ I.d I.l) d.parameters.bands.large
  rw [Nat.mul_sub,Nat.mul_sub] at h₁ h₂
  omega

theorem on_time (s : Bool) : Late I s (I.finalRank s) := by
  cases s <;> simp only [Late,Initial.finalRank,Initial.boundary,if_true,Bool.false_eq_true,
    if_false,Grid.stop] <;> omega

theorem few_tips (I : Initial L p K J B E h g N) (s : Bool) : I.components s ≤ m+1 := by
  have hn := I.selected.split.length_eq
  rw [List.length_append,List.length_map,List.length_range,List.length_finRange] at hn
  have := I.inner.copies.small
  rw [Initial.components]
  split <;> omega

include d in
theorem inner_span :
    I.finalRank true ≤ (beginAt I true).t + I.k*(131*h) := by
  have he : I.finalRank true ≤ 131*(h*I.k) :=
    d.parameters.bands.inner_stop I.lower I.upper I.inner.near₁ I.inner.high
  exact he.trans ((show 131*(h*I.k) = I.k*(131*h) by ring) ▸ Nat.le_add_left _ _)

include d in
theorem outer_span : I.finalRank false ≤ 2*(h*(h+B*m)) :=
  d.parameters.bands.outer_stop I.upper (v := I.offset) (by have := I.adjust; omega) I.translated

variable (c : Conditions J B h W Q n R)
include c

theorem ready_long (s : Bool) : n*n+1 ≤ if s then I.l else h := by
  have h₁ : 1 ≤ n*n := Nat.mul_pos c.pos c.pos
  have : 128*(n*n+1) ≤ h := by linarith only [c.room,h₁,Nat.zero_le R]
  have := I.inner.low
  split <;> omega

include d in
theorem ready_space (s : Bool) :
    (beginAt I s).t+3*n*(beginAt I s).w ≤ I.finalRank s := by
  have aux : ∀ x ≤ 40*(h+B*m), 3*n*x ≤ J*(h+B*m) := by
    intro x hx
    linarith only [Nat.mul_le_mul_right (h+B*m) c.bands,Nat.mul_le_mul_left (3*n) hx]
  cases s
  · have := aux h (by omega)
    rw [(outer_first I).1,(outer_first I).2]
    change h*h+3*n*h ≤ Grid.stop h B m E K J (h*h+h+2+I.shift+32*(B*B)*m) I.offset
    unfold Grid.stop
    omega
  · have := aux (q₀ I.d I.l) (by have := (inner_near d).2; have := I.upper; omega)
    change b₀ I.d I.l+3*n*q₀ I.d I.l ≤ Grid.stop h B m E K J (b₀ I.d I.l+6*I.k) 0
    unfold Grid.stop
    omega

theorem ready_finish (s : Bool) :
    let w := ht d s (I.finalRank s)
    let z := I.k-I.components s
    z ≤ w+2*Schedule.unit w n ∧ w ≤ z+2*Schedule.unit w n ∧
    4*I.finalRank s ≤ 4*I.u.V s+w ∧
    8*I.finalRank s ≤ 4*(I.u.U s+I.u.V s-I.k)+w := by
  obtain ⟨_,many,_,lo,hi⟩ := late_size d c (on_time s) le_rfl
  have he := few_tips I s
  have h₁ := (scarce d c).1
  have h₂ := (scarce d c).2.1
  have h₃ : I.components s ≤ Schedule.unit (ht d s (I.finalRank s)) n := by
    have := c.pos
    rw [Schedule.unit,Nat.le_div_iff_mul_le (by positivity)]
    linarith only [h₁,many,Nat.mul_le_mul_left (n*n) he,
      Nat.zero_le (n*n*(m+1)),Nat.zero_le I.k]
  have := (I.sizes s).width
  have := (I.sizes s).balance
  have := (imbalance_bound I.side I.color I.parent s).2
  dsimp only
  omega

theorem inner_many (t : ℕ) (lo : (beginAt I true).t ≤ t) (hi : t ≤ I.finalRank true) :
    I.k ≤ 2*ht d true t :=
  (late_size d c (s := true) (t := t) lo hi).2.1

#print axioms ready_long
#print axioms ready_space
#print axioms ready_finish
#print axioms inner_many
#print axioms inner_span

end Cut.Join.Grid.Width
