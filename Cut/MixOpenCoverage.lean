import Cut.MixOpenPayments

/-!
Recover the fixed vertex and length sets of an opening from its
depth diagram. Only sums at least S and the old site edges can
appear in the local length interval.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H : Finset T.V} {p q : T.V → ℤ}
    {X S M : ℕ} {A B : Finset ℕ} {E : Finset (ℕ × ℕ)} {a b : ℕ → T.V}

theorem Coords.frame (c : Coords T X S M A B a b q)
    (v : Seating T H p X A B E a b) (d : Diagram X S A B E)
    (room : 6*S < M) (old : Set.InjOn (fee T p) (arcs T.R H))
    (eq : Set.EqOn q p H) : Frame T H (A.image a ∪ B.image b) q X S M := by
  refine ⟨v.sub.trans subset_union_left,d.lo,c.labels d room,c.inj v d room old eq,c.bound d room,
    ?_,?_,?_⟩
  · intro i low hi
    let x := (i+X).toNat
    have m := d.first (mem_range.mpr (show x < X by unfold x; omega))
    refine mem_image.mpr ⟨a x,mem_union_left _ (mem_image_of_mem _ m),?_⟩
    rw [c.left _ m,firstAt]
    unfold x
    omega
  · intro i low hi
    let y := ((M : ℤ)+S-X-i).toNat
    have m := d.last (mem_range.mpr (show y < S-X by unfold y; omega))
    refine mem_image.mpr ⟨b y,mem_union_right _ (mem_image_of_mem _ m),?_⟩
    rw [c.right _ m,lastAt]
    unfold y
    omega
  intro i low hi
  let h := ((M : ℤ)+S-i).toNat
  obtain ⟨e,m,f⟩ := mem_image.mp (d.complete (mem_range.mpr
    (show h < S by unfold h; omega)))
  refine mem_image.mpr ⟨_,v.arc d m,?_⟩
  rw [(c.payment v d room m).1,paidAt,show e.1 + e.2 = h from f]
  unfold h
  omega

theorem Coords.charge_bound (c : Coords T X S M A B a b q)
    (v : Seating T H p X A B E a b) (d : Diagram X S A B E) (room : 6*S < M) :
    (charges T (A.image a ∪ B.image b) q M).card ≤ H.card + (E.card-S) := by
  let D := E.image (fun e => e.1+e.2)
  have covers : charges T (A.image a ∪ B.image b) q M ⊆
      (arcs T.R H).image (fee T q) ∪ (D \ range S).image (paidAt S M) := by
    intro w hw
    obtain ⟨m,_,hi⟩ := mem_filter.mp hw
    obtain ⟨z,e,rfl⟩ := mem_image.mp m
    rcases v.cases e with k|⟨t,ht,rfl⟩
    · exact mem_union_left _ (mem_image_of_mem _ k)
    have pay := (c.payment v d room ht).1
    rw [pay,paidAt] at hi
    have missed : t.1+t.2 ∈ D \ range S :=
      mem_sdiff.mpr ⟨mem_image_of_mem (fun e => e.1+e.2) ht,fun n => by
        have := mem_range.mp n; omega⟩
    exact mem_union_right _ (mem_image.mpr ⟨_,missed,pay.symm⟩)
  apply (card_le_card covers).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (card_image_le.trans (card_le_card (arcs_sub T.R H)))
  apply card_image_le.trans
  rw [card_sdiff_of_subset (show range S ⊆ D from d.complete),card_range]
  exact Nat.sub_le_sub_right card_image_le _

theorem Coords.fixed_labels (c : Coords T X S M A B a b q) :
    fixed T (A.image a ∪ B.image b) q M ⊆
      (A \ range X).image (firstAt X) ∪ (B \ range (S-X)).image (lastAt X S M) := by
  intro w hw
  obtain ⟨hit,lo,hi⟩ := mem_filter.mp hw
  obtain ⟨z,h,rfl⟩ := mem_image.mp hit
  rcases mem_union.mp h with l|r
  · obtain ⟨i,m,rfl⟩ := mem_image.mp l
    rw [c.left _ m,firstAt] at lo
    exact mem_union_left _ (mem_image.mpr
      ⟨i,mem_sdiff.mpr ⟨m,fun n => by have := mem_range.mp n; omega⟩,(c.left _ m).symm⟩)
  obtain ⟨i,m,rfl⟩ := mem_image.mp r
  rw [c.right _ m,lastAt] at hi
  exact mem_union_right _ (mem_image.mpr
    ⟨i,mem_sdiff.mpr ⟨m,fun n => by have := mem_range.mp n; omega⟩,(c.right _ m).symm⟩)

#print axioms Coords.frame
#print axioms Coords.charge_bound
#print axioms Coords.fixed_labels

end Cut.MixOpen
