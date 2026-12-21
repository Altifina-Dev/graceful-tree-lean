import Cut.JoinOffsets

/-!
The actual exceptional edges of the inner opening. Their two endpoint
positions are absolute ranks. Their payments run from zero to d−1,
and their contributions give the required corrected moment.
-/

namespace Cut.Join.Grid

open G57

variable {m q N : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {side color : Principal m → Bool} {cut : Fin m}
    {parent : Principal m → Principal m} {height z : Principal m → ℕ}
    {E B J k h d l r Z M g base : ℕ} {bs : List ℕ} {es : List Exception}

def asEdge (base : ℕ) (e : Exception) := Opening.Edge.exception (base+e.1) (e.2-1)

namespace Planted

variable (pl : Planted base g k bs d Z es)
include pl

theorem lengths_pos {a : Exception} (ha : a ∈ es) : 1 ≤ a.2 ∧ a.2 ≤ d := by
  obtain ⟨i,hi,he⟩ := List.mem_map.mp (pl.lengths.subset (List.mem_map_of_mem ha))
  have := List.mem_range.mp hi
  omega

theorem endpoints {a : Exception} (ha : a ∈ es) :
    [(asEdge base a).left,(asEdge base a).right] = tips base a := by
  have := pl.lengths_pos ha
  simp [asEdge,Opening.Edge.left,Opening.Edge.right,tips,Nat.add_assoc,
    Nat.sub_add_cancel this.1]

theorem pays :
    ((es.map (asEdge base)).map Opening.Edge.payment).Perm (List.range d) := by
  have he := pl.lengths.map Nat.pred
  simpa [List.map_map,Function.comp_def,asEdge,Opening.Edge.payment,Nat.pred_eq_sub_one] using he

theorem halves {h m : ℕ} (cp : Copies k h m d) :
    ∃ left right, es = left ++ right ∧ left.length = d/2 ∧ right.length = d/2 := by
  have := cp.even
  refine ⟨es.take (d/2),es.drop (d/2),(List.take_append_drop _ _).symm,?_,?_⟩
  · rw [List.length_take,pl.count]; omega
  · rw [List.length_drop,pl.count]; omega

end Planted

theorem paid_corrections (es : List Exception) (d l : ℕ) :
    ((es.map (asEdge (b₀ d l))).map Opening.Edge.correction).sum =
      corrections d l (es.map Prod.fst) := by
  simp only [corrections,List.map_map,Function.comp_def,asEdge,Opening.Edge.correction]

theorem grid_small (hj : 200 ≤ J) (hb : 2000000*J*E ≤ B) (lower : h+B*m ≤ 64*k) :
    5000000*(E*m) ≤ k := by
  have h₁ := Nat.mul_le_mul_right m hb
  have h₂ := Nat.mul_le_mul_right (E*m) hj
  rw [Nat.mul_assoc (2000000*J),Nat.mul_assoc 2000000] at h₁
  omega

theorem offset_room (hm : 3 ≤ m) (hg : 0 < g) (he : g ≤ E)
    (tiny : 5000000*(E*m) ≤ k) (hd : d ≤ m) (hl : bs.length = m+1) :
    100*(d+g+2+2*g*(4*(bs.length+2*d))) ≤ k := by
  have hg' := Nat.mul_le_mul_right m he
  have hm' := Nat.le_mul_of_pos_left m hg
  have h₁ := Nat.le_mul_of_pos_right g (show 0 < m by omega)
  have h₂ := Nat.mul_le_mul_left g (show 4*(bs.length+2*d) ≤ 16*m by omega)
  rw [show g*(16*m) = 16*(g*m) by ring] at h₂
  rw [Nat.mul_assoc 2 g]
  omega

theorem grid_interval (grid : Coordinates side parent z) (hm : 3 ≤ m)
    (hj : 200 ≤ J) (he : 1 ≤ E) (tiny : 5000000*(E*m) ≤ k)
    (hi : J*q₀ d l ≤ J*k+k) (off : Offset k d l M r Z) (x : Principal m) :
    b₀ d l + q₀ d l < innerRanks z E d l r x ∧
    innerRanks z E d l r x < b₀ d l + 4*k := by
  have := Nat.mul_le_mul_right (q₀ d l-k) hj
  rw [Nat.mul_sub,Nat.mul_sub] at this
  have ht := Nat.le_mul_of_pos_left m he
  have hs := small_coordinate grid hm E x
  rw [Nat.mul_assoc 3] at hs
  have hl : l ≤ q₀ d l := Nat.le_mul_of_pos_left l (by omega)
  have hp := off.positive
  have hr := off.root
  unfold innerRanks
  omega

structure Inner (side color : Principal m → Bool) (parent : Principal m → Principal m)
    (z : Principal m → ℕ) (J E g h k d l r : ℕ) (es : List Exception) : Prop where
  copies : Copies k h m d
  low : h ≤ 128*l
  high : l ≤ 129*h
  near₁ : J*q₀ d l ≤ J*k+k
  near₂ : J*k ≤ J*q₀ d l+k
  range : ∀ x, b₀ d l + q₀ d l < innerRanks z E d l r x ∧
    innerRanks z E d l r x < b₀ d l + 4*k
  exceptions : ∃ Z, Planted (b₀ d l) g k (principals (innerRanks z E d l r)) d Z es
  exactSum : 2*(moment side parent true (innerRanks z E d l r) +
      ((es.map (asEdge (b₀ d l))).map Opening.Edge.correction).sum) =
      2*(k:ℤ)*(k-1)+imbalance side color parent true * (imbalance side color parent true-1)

theorem prepare_exceptions (hr : PairRoots p cut side parent height)
    (hd : Division L p q side color cut) (grid : Coordinates side parent z)
    (hm : 3 ≤ m) (hj : 200 ≤ J) (hg : 0 < g) (he : g ≤ E)
    (hb : 2000000*J*E ≤ B) (hh : 40*B ≤ h)
    (lower : h+B*m ≤ 64*k) (upper : k ≤ 20*(h+B*m)) :
    ∃ d l r es, Inner side color parent z J E g h k d l r es := by
  have he' : 1 ≤ E := by omega
  obtain ⟨d,l,M,r,Z,cp,lo,up,hi,hq,off,eq⟩ :=
    prepare_inner hr hd grid hm hj he' hb hh lower upper
  have tiny := grid_small hj hb lower
  have len : (principals (innerRanks z E d l r)).length = m+1 := by simp [principals]
  obtain ⟨es,pl⟩ := plant (b₀ d l) cp off hg (offset_room hm hg he tiny cp.small len)
  refine ⟨d,l,r,es,cp,lo,up,hi,hq,grid_interval grid hm hj he' tiny hi off,⟨Z,pl⟩,?_⟩
  rw [paid_corrections]
  exact eq _ (by rw [List.length_map,pl.count]) pl.total

#print axioms Planted.pays
#print axioms Planted.halves
#print axioms grid_interval
#print axioms prepare_exceptions

end Cut.Join.Grid
