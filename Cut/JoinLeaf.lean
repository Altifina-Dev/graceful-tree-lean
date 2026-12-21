import Cut.JoinBranches

/-!
Moving an outer leaf to the top of the grid. The extra offset can be
chosen after fixing all other vertices and changes the total span by
exactly that amount.
-/

namespace Cut.Join

open G57 Finset

variable {m q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {side color : Principal m → Bool} {cut : Fin m}
    {parent : Principal m → Principal m} {height z : Principal m → ℕ}

def outerSet (side : Principal m → Bool) := univ.filter (fun x => side x = false)

theorem outer_card (hd : Division L p q side color cut) :
    m+1 ≤ 2*(outerSet side).card := by
  have ht := filter_card_add_filter_neg_card_eq_card (s := univ) (fun x => side x = true)
  rw [card_univ,Fintype.card_option,Fintype.card_fin] at ht
  have := hd.small
  have he : outerSet side = univ.filter (fun x => ¬side x = true) := by
    ext x; simp [outerSet]
  rw [he]
  omega

structure OuterLeaf (side : Principal m → Bool) (parent : Principal m → Principal m)
    (v : Principal m) : Prop where
  outer : side v = false
  leaf : ∀ x, parent x ≠ v

theorem outer_leaf (hd : Division L p q side color cut) (hr : PairRoots p cut side parent height)
    (hm : 3 ≤ m) : ∃ v, OuterLeaf side parent v := by
  have hc := outer_card hd
  obtain ⟨v,hv,highest⟩ := exists_max_image (outerSet side) height (card_pos.mp (by omega))
  have hs := (mem_filter.mp hv).2
  have unique (x) (hx : parent x = v) : x = v := by
    have sx : side x = false := by rw [← hr.same x,hx,hs]
    have hx' := highest x (mem_filter.mpr ⟨mem_univ _,sx⟩)
    by_contra hn
    have := hr.fall x (by rw [hx]; exact Ne.symm hn)
    rw [hx] at this
    omega
  refine ⟨v,hs,?_⟩
  intro x hx
  have he : parent v = v := by rwa [unique x hx] at hx
  have := hr.root_child hd hm hs he
  have lt : (univ.filter (fun y => parent y = v)).card ≤ 1 :=
    card_le_one.mpr (fun y hy a ha =>
      (unique y (mem_filter.mp hy).2).trans (unique a (mem_filter.mp ha).2).symm)
  omega

namespace Grid

def move (z : Principal m → ℕ) (v : Principal m) (unit δ : ℕ) (x : Principal m) :=
  if x = v then 10*unit*m + δ else unit*z x

def separated (unit a b : ℕ) := a + unit ≤ b ∨ b + unit ≤ a

theorem multiples {unit a b : ℕ} (h : a ≠ b) : separated unit (unit*a) (unit*b) := by
  rcases Nat.lt_or_gt_of_ne h with l | l
  · left
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ l
  · right
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ l

structure Spaced (side : Principal m → Bool) (parent : Principal m → Principal m)
    (unit : ℕ) (p : Principal m → ℕ) : Prop where
  zero : ∀ x, parent x = x → p x = 0
  order : ∀ x, parent x ≠ x → p (parent x) + unit ≤ p x
  vertices : ∀ x y, side x = side y → x ≠ y → separated unit (p x) (p y)
  edges : ∀ x y, side x = side y → x ≠ y → parent x ≠ x → parent y ≠ y →
    separated unit (p x + p (parent x)) (p y + p (parent y))

variable {v : Principal m} {unit δ : ℕ}
    (grid : Coordinates side parent z) (leaf : OuterLeaf side parent v)

include grid in
theorem small_coordinate (hm : 3 ≤ m) (unit : ℕ) (x : Principal m) :
    unit*z x ≤ 3*unit*m := by
  rw [show 3*unit*m = unit*(3*m) by ring]
  exact Nat.mul_le_mul_left _ (by have := grid.bound x; omega)

include grid leaf in
theorem move_spaced (hm : 3 ≤ m) (unit δ : ℕ) :
    Spaced side parent unit (move z v unit δ) := by
  have hu : unit ≤ unit*m := Nat.le_mul_of_pos_right _ (by omega)
  have low (x) : unit*z x ≤ 3*(unit*m) := by
    rw [← Nat.mul_assoc]
    exact small_coordinate grid hm unit x
  have upper : 10*unit*m = 10*(unit*m) := Nat.mul_assoc ..
  constructor
  · intro x hx
    have hn : x ≠ v := fun e => leaf.leaf x (hx.trans e)
    simp [move,hn,grid.zero x hx]
  · intro x hx
    rw [move,if_neg (leaf.leaf _),move]
    split
    · have := low (parent x)
      omega
    · rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (grid.order x hx)
  · intro x y hs hne
    have h₁ := low x
    have h₂ := low y
    rw [move,move]
    split
    · rename_i h
      rw [if_neg (fun e => hne (h.trans e.symm))]
      exact Or.inr (by omega)
    split
    · exact Or.inl (by omega)
    exact multiples (fun he => hne (grid.distinct x y hs he))
  · intro x y hs hne hx hy
    have h₁ := low x
    have h₂ := low y
    have h₃ := low (parent x)
    have h₄ := low (parent y)
    simp only [move,if_neg (leaf.leaf _)]
    split
    · rename_i h
      rw [if_neg (fun e => hne (h.trans e.symm))]
      exact Or.inr (by omega)
    split
    · exact Or.inl (by omega)
    rw [← Nat.mul_add,← Nat.mul_add]
    exact multiples (fun he => hne (grid.edges x y hs hx hy he))

end Grid

#print axioms outer_leaf
#print axioms Grid.move_spaced

namespace Grid

variable {v : Principal m} {unit δ : ℕ}
    (grid : Coordinates side parent z) (leaf : OuterLeaf side parent v)

def total (side : Principal m → Bool) (parent : Principal m → Principal m)
    (z : Principal m → ℕ) := ∑ x ∈ outerSet side, span parent z x

include leaf in
theorem total_move (z : Principal m → ℕ) (unit δ : ℕ) :
    total side parent (move z v unit δ) =
      (∑ x ∈ (outerSet side).erase v, unit * span parent z x) +
        (10*unit*m + δ - unit*z (parent v)) := by
  have hm : v ∈ outerSet side := mem_filter.mpr ⟨mem_univ _,leaf.outer⟩
  rw [total,← add_sum_erase _ _ hm,Nat.add_comm]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro x hx
    simp only [span,move,if_neg (mem_erase.mp hx).1,if_neg (leaf.leaf _),Nat.mul_sub]
  · simp [span,move,leaf.leaf]

include grid leaf in
theorem move_adjustment (hm : 3 ≤ m) (unit δ : ℕ) :
    total side parent (move z v unit δ) = total side parent (move z v unit 0) + δ := by
  rw [total_move leaf,total_move leaf]
  have := small_coordinate grid hm unit (parent v)
  rw [Nat.mul_assoc 3] at this
  rw [Nat.mul_assoc 10]
  omega

include grid leaf in
theorem total_upper (hm : 3 ≤ m) (unit : ℕ) :
    total side parent (move z v unit 0) ≤ 12*unit*m*m := by
  rw [total_move leaf]
  have a : ∑ x ∈ (outerSet side).erase v, unit * span parent z x ≤
      ∑ _ ∈ (outerSet side).erase v, 3*unit*m :=
    Finset.sum_le_sum (fun x _ => (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans
      (small_coordinate grid hm unit x))
  rw [sum_const,smul_eq_mul] at a
  have hc := card_le_univ ((outerSet side).erase v)
  rw [Fintype.card_option,Fintype.card_fin] at hc
  have b := a.trans (Nat.mul_le_mul_right _ hc)
  calc
    _ ≤ (m+1)*(3*unit*m)+10*unit*m := Nat.add_le_add b (by omega)
    _ = unit*m*(3*m+13) := by ring
    _ ≤ unit*m*(12*m) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

include grid leaf in
theorem total_lower (hm : 3 ≤ m) (hu : 0 < unit)
    (initial : ∀ t, 512*unit ≤ t → t ≤ 32*unit*m →
      t*t ≤ 524288*unit * prefixSpan side parent z v unit t) :
    unit*m*m ≤ 512 * total side parent (move z v unit 0) := by
  rw [total_move leaf]
  by_cases large : 16 ≤ m
  · have lo : 512*unit ≤ 32*unit*m := by
      rw [show 512*unit = 32*unit*16 by ring]
      exact Nat.mul_le_mul_left _ large
    have le : prefixSpan side parent z v unit (32*unit*m) ≤
        ∑ x ∈ (outerSet side).erase v, unit * span parent z x := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
      intro x hx
      obtain ⟨_,hs,hn,_⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 1024*unit by omega)
    calc
      _ = (32*unit*m)*(32*unit*m) := by ring
      _ ≤ _ := initial _ lo le_rfl
      _ ≤ 524288*unit * ((∑ x ∈ (outerSet side).erase v, unit * span parent z x) +
          (10*unit*m + 0 - unit*z (parent v))) :=
        Nat.mul_le_mul_left _ (le.trans (Nat.le_add_right _ _))
      _ = _ := by ring
  · have h := small_coordinate grid hm unit (parent v)
    rw [Nat.mul_assoc 3] at h
    have a := Nat.mul_le_mul_left (unit*m) (show m ≤ 16 by omega)
    rw [Nat.mul_assoc 10]
    omega

end Grid

#print axioms Grid.total_upper
#print axioms Grid.total_lower
#print axioms Grid.move_adjustment

end Cut.Join
