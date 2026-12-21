import Cut.MixOpenMarket

/-!
The left depths split into four disjoint families. Site and gap
labels use even depths, separated by the grid. The replacement
bills are odd, and all are above the initial path.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H C : Finset T.V} {p : T.V → ℤ}
    {L X S D : ℕ} {u f : ℕ → ℕ} {r : ℕ → T.V}

def targets (L X S : ℕ) (u f : ℕ → ℕ) :=
  (gaps X S u).image (fun h => left L h (f h))

theorem Scale.extra_bound (s : Scale L X S D u)
    {i : ℕ} (h : i ∈ extras L X S u f) :
    i < S ∧ (20*i ≤ S ∨ i ∈ targets L X S u f) := by
  rcases mem_union.mp h with m|m
  · rcases mem_union.mp m with n|n
    · have low := mem_range.mp ((lead_facts s.origin_cases).2.2.1 n)
      have := s.big
      have := s.room
      omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp n
    have := s.low (special_sub hj)
    omega
  obtain ⟨j,hj,rfl⟩ := mem_image.mp m
  have := (s.gap hj).1
  exact ⟨by unfold left; omega,.inr (mem_image_of_mem (fun h => left L h (f h)) hj)⟩

theorem Market.no_extra (s : Market T H C p L X S D u f r) :
    Disjoint (H.image (slot X p)) (extras L X S u f) := by
  apply disjoint_left.mpr
  intro i hi h
  obtain ⟨low,grid,even⟩ := s.slot_grid hi
  rcases mem_union.mp h with m|m
  · rcases mem_union.mp m with n|n
    · rcases s.scale.origin_cases with x|x <;> simp [firsts,x] at n
      omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp n
    have := s.scale.odd (special_sub hj)
    omega
  obtain ⟨j,hj,rfl⟩ := mem_image.mp m
  exact (s.repairs.good _ hj).avoids grid

theorem Scale.no_bill (s : Scale L X S D u) :
    Disjoint (firsts X) ((special L X S).image (bill L X u)) := by
  apply disjoint_left.mpr
  intro i hi h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  have := mem_range.mp ((lead_facts s.origin_cases).2.2.1 hi)
  have := (s.read (special_sub hj)).1
  omega

theorem Scale.no_patch (s : Scale L X S D u) (a : Choices L X S (gaps X S u) f) :
    Disjoint (firsts X ∪ (special L X S).image (bill L X u)) (targets L X S u f) := by
  apply disjoint_left.mpr
  intro i hi h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  rcases mem_union.mp hi with m|m
  · have := mem_range.mp ((lead_facts s.origin_cases).2.2.1 m)
    have := (a.good _ hj).safe
    omega
  obtain ⟨i,u,e⟩ := mem_image.mp m
  have := (a.good _ hj).even
  have := s.odd (special_sub u)
  omega

theorem Market.diagram (s : Market T H C p L X S D u f r) :
    Diagram X S (lhs L X S u f H p) (range S) (paid L X S u f) := by
  have big := s.scale.big
  have room := s.scale.room
  have lo := s.scale.start
  obtain ⟨le,_,_,lead,_,_⟩ := lead_facts s.scale.origin_cases
  have init : firsts X ⊆ lhs L X S u f H p :=
    subset_union_left.trans (subset_union_left.trans subset_union_right)
  refine ⟨by omega,?_,?_,le.trans init,?_,?_,
    s.scale.paid_unique s.repairs,s.scale.paid_all s.repairs⟩
  · intro i hi
    rcases mem_union.mp hi with m|m
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp m
      have := s.small v hv
      omega
    have := (s.scale.extra_bound m).1
    omega
  · intro i hi
    have := mem_range.mp hi
    omega
  · intro i hi
    exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp hi) (Nat.sub_le _ _))
  intro e h
  rcases mem_union.mp h with k|k
  · rcases mem_union.mp k with u|u
    · rcases mem_union.mp u with v|v
      · obtain ⟨x,y⟩ := mem_product.mp (lead v)
        have := mem_range.mp y
        exact mem_product.mpr ⟨init x,mem_range.mpr (by omega)⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp v
      exact mem_product.mpr ⟨mem_union_left _ (s.line hy),
        mem_range.mpr (mem_Ico.mp (mem_sdiff.mp hy).1).2⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp u
    have small := s.scale.head (special_sub hi)
    have early := leap (by omega : 16 ≤ L) (back_lt (mem_Icc.mp (special_sub hi)).1)
    exact mem_product.mpr ⟨mem_union_right _ (mem_union_left _ (mem_union_right _
      (mem_image_of_mem _ hi))),mem_range.mpr (show spur L (back i) < S by omega)⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp k
  have early := s.scale.head (s.repairs.good _ hi).inside
  exact mem_product.mpr ⟨mem_union_right _ (mem_union_right _
    (mem_image_of_mem (fun h => left L h (f h)) hi)),
    mem_range.mpr (show spur L (f i) < S by omega)⟩

#print axioms Market.diagram
#print axioms Market.no_extra

end Cut.MixOpen
