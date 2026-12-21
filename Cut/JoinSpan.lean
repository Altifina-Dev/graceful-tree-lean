import Cut.JoinGrid

/-!
Quadratic growth of the total span on the initial part of the outer
grid. Among the children of the first 4j nonleaves, at least 2j have
span at least 2j and coordinate at most 24j. Only the degree condition
on the outer nonleaves is used.
-/

namespace Cut.Join.Grid

open Finset G57

variable {m q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {side color : Principal m → Bool} {cut : Fin m}
    {parent : Principal m → Principal m} {height value : Principal m → ℕ}

def broad (side : Principal m → Bool) (parent : Principal m → Principal m) :=
  ∀ x, side x = false → branch parent x = true →
    2 ≤ (univ.filter (fun y => parent y = x)).card

def early (side : Principal m → Bool) (parent : Principal m → Principal m)
    (value : Principal m → ℕ) (n : ℕ) :=
  (group side parent false true).filter (fun x => index side parent value x < n)

def children (parent : Principal m → Principal m) (t : Finset (Principal m)) :=
  univ.filter (fun x => parent x ∈ t)

def nearby (side : Principal m → Bool) (parent : Principal m → Principal m)
    (value : Principal m → ℕ) (n : ℕ) :=
  (children parent (early side parent value n)).filter (fun x => index side parent value x < 2*n)

theorem early_size (side : Principal m → Bool) (parent : Principal m → Principal m)
    (value : Principal m → ℕ) (n : ℕ) :
    n ≤ (early side parent value n).card ∨
    early side parent value n = group side parent false true := by
  let t := group side parent false true
  let outside := t.filter (fun x => n ≤ index side parent value x)
  by_cases hn : outside.Nonempty
  · left
    obtain ⟨x,hx,hmin⟩ := exists_min_image outside value hn
    obtain ⟨hg,hi⟩ := mem_filter.mp hx
    apply hi.trans
    unfold index
    apply card_le_card
    obtain ⟨ha,hb⟩ := (mem_filter.mp hg).2
    rw [ha,hb]
    intro y hy
    obtain ⟨hy,hlt⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy,lt_of_not_ge (fun h => hlt.not_ge
      (hmin _ (mem_filter.mpr ⟨hy,h⟩)))⟩
  · right
    apply filter_eq_self.mpr
    intro x hx
    exact lt_of_not_ge (fun h => hn ⟨x,mem_filter.mpr ⟨hx,h⟩⟩)

theorem children_count (hb : broad side parent) (n : ℕ) :
    2 * (early side parent value n).card ≤
      (children parent (early side parent value n)).card := by
  let t := early side parent value n
  have le : ∑ _ ∈ t, (2:ℕ) ≤ ∑ x ∈ t, (univ.filter (fun y => parent y = x)).card := by
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨hs,hi⟩ := (mem_filter.mp (mem_filter.mp hx).1).2
    exact hb x hs hi
  rw [sum_const,smul_eq_mul,Nat.mul_comm,
    sum_card_fiberwise_eq_card_filter univ t parent] at le
  exact le

variable (hr : PairRoots p cut side parent height) (ho : Order parent value)
    (hd : Division L p q side color cut)

include hr hd in
theorem enough (hb : broad side parent) {n : ℕ} (hm : 4*n ≤ m+1) :
    2*n ≤ (children parent (early side parent value n)).card := by
  rcases early_size side parent value n with h | h
  · exact (Nat.mul_le_mul_left _ h).trans (children_count hb n)
  rw [h]
  have he : children parent (group side parent false true) =
      univ.filter (fun x => ¬ side x = true) := by
    ext x
    simp [children,group,hr.same,parent_branch]
  rw [he]
  have ht := filter_card_add_filter_neg_card_eq_card (s := univ) (fun x => side x = true)
  rw [card_univ,Fintype.card_option,Fintype.card_fin] at ht
  have := hd.small
  omega

include hr ho in
theorem parent_mono {x y : Principal m} (hs : side x = side y) (hy : parent y ≠ y)
    (hlt : value x < value y) :
    index side parent value (parent x) ≤ index side parent value (parent y) := by
  apply index_mono ((hr.same _).trans (hs.trans (hr.same _).symm))
    ((parent_branch _ _).trans (parent_branch _ _).symm)
  by_cases hx : parent x = x
  · rw [hx,ho.zero _ hx]
    omega
  · exact ho.monotone hx hy hlt.le

include hr ho hd in
theorem nearby_size (hb : broad side parent) {n : ℕ} (hm : 4*n ≤ m+1) :
    2*n ≤ (nearby side parent value n).card := by
  let pool := children parent (early side parent value n)
  let outside := pool.filter (fun x => 2*n ≤ index side parent value x)
  by_cases hn : outside.Nonempty
  · obtain ⟨x,hx,hmin⟩ := exists_min_image outside value hn
    obtain ⟨hg,hi⟩ := mem_filter.mp hx
    obtain ⟨hp,hp'⟩ := mem_filter.mp (mem_filter.mp hg).2
    have hs := (hr.same x).symm.trans (mem_filter.mp hp).2.1
    have hx : parent x ≠ x := by intro he; rw [he] at hp'; omega
    apply hi.trans
    unfold index
    apply card_le_card
    intro y hy
    obtain ⟨hy,hlt⟩ := mem_filter.mp hy
    have sy := (mem_filter.mp hy).2.1
    have py : parent y ∈ early side parent value n := by
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        (hr.same y).trans (sy.trans hs),parent_branch _ _⟩,
        lt_of_le_of_lt (parent_mono hr ho sy hx hlt) hp'⟩
    have hy' : y ∈ pool := mem_filter.mpr ⟨mem_univ _,py⟩
    exact mem_filter.mpr ⟨hy',lt_of_not_ge (fun h => hlt.not_ge
      (hmin _ (mem_filter.mpr ⟨hy',h⟩)))⟩
  · have he : nearby side parent value n = pool := by
      apply filter_eq_self.mpr
      exact fun x hx => lt_of_not_ge (fun h => hn ⟨x,mem_filter.mpr ⟨hx,h⟩⟩)
    rw [he]
    exact enough hr hd hb hm

#print axioms nearby_size

def span (parent : Principal m → Principal m) (z : Principal m → ℕ) (x : Principal m) :=
  z x - z (parent x)

theorem nearby_bounds {x : Principal m} {j : ℕ} (hx : x ∈ nearby side parent value (4*j)) :
    index side parent value (parent x) < 4*j ∧ place side parent value x ≤ 24*j := by
  obtain ⟨hm,hi⟩ := mem_filter.mp hx
  have hp := (mem_filter.mp (mem_filter.mp hm).2).2
  exact ⟨hp,by unfold place; split <;> omega⟩

include hr in
theorem nearby_outer {x : Principal m} {n : ℕ} (hx : x ∈ nearby side parent value n) :
    side x = false := by
  rw [← hr.same x]
  exact (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).2).1).2.1

include hr ho hd in
theorem light_count (j : ℕ) :
    ((nearby side parent value (4*j)).filter (fun x =>
      span parent (place side parent value) x < 2*j)).card ≤ 6*j := by
  let t := (nearby side parent value (4*j)).filter (fun x =>
    span parent (place side parent value) x < 2*j)
  let f := fun x => index side parent value x + if branch parent x then 0 else 5*j
  have bound (x) (hx : x ∈ t) : f x < 6*j ∧ (f x < 5*j ↔ branch parent x = true) := by
    obtain ⟨hm,hl⟩ := mem_filter.mp hx
    have := (nearby_bounds hm).1
    rw [span,at_parent,place] at hl
    unfold f
    cases hb : branch parent x <;> simp [hb] at hl ⊢ <;> omega
  have inj : Set.InjOn f (↑t) := by
    intro x hx y hy he
    have hs := (nearby_outer hr (mem_filter.mp hx).1).trans
      (nearby_outer hr (mem_filter.mp hy).1).symm
    have hb : branch parent x = branch parent y := by
      have ha := (bound x hx).2
      have hb := (bound y hy).2
      rw [he] at ha
      cases h₁ : branch parent x <;> cases h₂ : branch parent y <;> simp_all only [Bool.false_eq_true,
        iff_false,iff_true]
      contradiction
    unfold f at he
    rw [hb] at he
    have hi := Nat.add_right_cancel he
    apply ho.unique hr hd hs
    rcases lt_trichotomy (value x) (value y) with l | eq | r
    · exact ((index_strict hs hb l).ne hi).elim
    · exact eq
    · exact ((index_strict hs.symm hb.symm r).ne hi.symm).elim
  have sub : t.image f ⊆ range (6*j) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (bound x hx).1
  have hc := card_le_card sub
  rw [card_range,card_image_of_injOn inj] at hc
  exact hc

include hr ho hd in
theorem many_spans (hb : broad side parent) {j : ℕ} (hm : 16*j ≤ m+1) :
    ∃ S : Finset (Principal m), 2*j ≤ S.card ∧
      ∀ x ∈ S, side x = false ∧ place side parent value x ≤ 24*j ∧
        2*j ≤ span parent (place side parent value) x := by
  let t := nearby side parent value (4*j)
  let light := fun x => span parent (place side parent value) x < 2*j
  have ht : 2*(4*j) ≤ t.card := nearby_size hr ho hd hb (by omega)
  have hc := filter_card_add_filter_neg_card_eq_card (s := t) light
  have hl : (t.filter light).card ≤ 6*j := light_count hr ho hd j
  refine ⟨t.filter (fun x => ¬light x),by omega,?_⟩
  intro x hx
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  exact ⟨nearby_outer hr hx,(nearby_bounds hx).2,le_of_not_gt h⟩

#print axioms many_spans

def prefixSpan (side : Principal m → Bool) (parent : Principal m → Principal m)
    (z : Principal m → ℕ) (omitVertex : Principal m) (unit t : ℕ) :=
  ∑ x ∈ univ.filter (fun x => side x = false ∧ x ≠ omitVertex ∧ unit*z x ≤ t),
    unit * span parent z x

include hr ho hd in
/-- The special leaf may be moved later. We omit its span in the lower bound. -/
theorem prefix_bound (hb : broad side parent) (v : Principal m) {unit t : ℕ}
    (hu : 0 < unit) (lo : 512*unit ≤ t) (hi : t ≤ 32*unit*m) :
    t*t ≤ 524288*unit * prefixSpan side parent (place side parent value) v unit t := by
  let j := t / (512*unit)
  have hj : 0 < j := Nat.div_pos lo (by omega)
  have ht : 512*unit*j ≤ t := Nat.mul_div_le _ _
  have bound : 16*j ≤ m+1 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 32*unit by omega)
    rw [show 32*unit*(16*j) = 512*unit*j by ring,Nat.mul_succ]
    omega
  obtain ⟨S,hS,he⟩ := many_spans hr ho hd hb bound
  let z := place side parent value
  have sub : S.erase v ⊆ univ.filter (fun x => side x = false ∧ x ≠ v ∧ unit*z x ≤ t) := by
    intro x hx
    obtain ⟨hn,hx⟩ := mem_erase.mp hx
    obtain ⟨hs,hx,_⟩ := he x hx
    refine mem_filter.mpr ⟨mem_univ _,hs,hn,?_⟩
    exact (Nat.mul_le_mul_left unit hx).trans (by
      rw [show unit*(24*j) = 24*(unit*j) by ring]
      rw [Nat.mul_assoc] at ht
      omega)
  have lower : j * (unit*(2*j)) ≤ prefixSpan side parent z v unit t := by
    calc
      _ ≤ (S.erase v).card * (unit*(2*j)) :=
        Nat.mul_le_mul_right _ (by
          by_cases hv : v ∈ S
          · rw [card_erase_of_mem hv]; omega
          · rw [erase_eq_of_notMem hv]; omega)
      _ = ∑ _ ∈ S.erase v, unit*(2*j) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ x ∈ S.erase v, unit * span parent z x :=
        Finset.sum_le_sum (fun x hx =>
          Nat.mul_le_mul_left _ (he x (mem_of_mem_erase hx)).2.2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  have le : t ≤ 1024*unit*j := by
    have := Nat.lt_mul_div_succ t (show 0 < 512*unit by omega)
    change t < 512*unit*(j+1) at this
    rw [Nat.mul_succ] at this
    rw [show 1024*unit*j = 2*(512*unit*j) by ring]
    have := Nat.le_mul_of_pos_right (512*unit) hj
    omega
  calc
    _ ≤ (1024*unit*j)*(1024*unit*j) := Nat.mul_le_mul le le
    _ = 524288*unit * (j * (unit*(2*j))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lower

#print axioms prefix_bound

end Cut.Join.Grid
