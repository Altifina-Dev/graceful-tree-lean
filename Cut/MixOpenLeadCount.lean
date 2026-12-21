import Cut.MixOpenLead

/-!
The three deficit sets have the expected total cardinality.
Realizing them all therefore proves distinctness of the paid
depth sums, including the overshoot.
-/

namespace Cut.MixOpen
open Finset
open scoped Classical

variable {L X S D : ℕ} {u f : ℕ → ℕ}

def planned (X S : ℕ) (u : ℕ → ℕ) :=
  range (3*X) ∪ (depths X S).image (plan X u) ∪ gaps X S u

theorem Scale.planned_size (s : Scale L X S D u) :
    (planned X S u).card = S+X+(gaps X S u).card := by
  let W := (depths X S).image (plan X u)
  have a : Disjoint (range (3*X)) W := by
    apply disjoint_left.mpr
    intro h hh m
    obtain ⟨y,hy,rfl⟩ := mem_image.mp m
    have := (mem_Ico.mp hy).1
    have := mem_range.mp hh
    unfold plan at *
    omega
  have b : Disjoint (range (3*X) ∪ W) (gaps X S u) := by
    apply disjoint_left.mpr
    intro h hh m
    obtain ⟨e,no⟩ := mem_sdiff.mp m
    exact (mem_range.mp ((mem_union.mp hh).resolve_right no)).not_ge (mem_Ico.mp e).1
  rw [planned,card_union_of_disjoint b,card_union_of_disjoint a,card_range,
    card_image_of_injOn s.inj,depths,Nat.card_Ico]
  have := s.big
  have := s.start
  have := s.room
  omega

theorem Scale.realizes (s : Scale L X S D u) (a : Choices L X S (gaps X S u) f) :
    planned X S u ⊆ (paid L X S u f).image (fun e => e.1+e.2) := by
  intro h hh
  rcases mem_union.mp hh with t|t
  · rcases mem_union.mp t with p|p
    · rw [← (lead_facts s.origin_cases).2.2.2.2.1] at p
      obtain ⟨e,m,q⟩ := mem_image.mp p
      exact mem_image.mpr ⟨e,mem_union_left _ (mem_union_left _ (mem_union_left _ m)),q⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp p
    by_cases replace : y ∈ (special L X S).image (spur L)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp replace
      exact mem_image.mpr ⟨_,mem_union_left _ (mem_union_right _
        (mem_image_of_mem (before L X u) hi)),s.read_before hi⟩
    have m : y ∈ ordinary L X S := mem_sdiff.mpr ⟨hy,replace⟩
    refine mem_image.mpr ⟨(supply X u y,y),mem_union_left _ (mem_union_left _
      (mem_union_right _ (mem_image.mpr ⟨y,m,rfl⟩))),?_⟩
    change supply X u y+y = plan X u y
    unfold supply plan
    omega
  exact mem_image.mpr ⟨_,mem_union_right _ (mem_image_of_mem (patch L f) t),a.read t⟩

theorem Scale.paid_unique (s : Scale L X S D u) (a : Choices L X S (gaps X S u) f) :
    Set.InjOn (fun e => e.1+e.2) (paid L X S u f : Set (ℕ × ℕ)) := by
  apply card_image_iff.mp
  apply Nat.le_antisymm card_image_le
  exact (s.paid_size f).trans (s.planned_size.symm.le.trans (card_le_card (s.realizes a)))

theorem Scale.paid_all (s : Scale L X S D u) (a : Choices L X S (gaps X S u) f) :
    range S ⊆ (paid L X S u f).image (fun e => e.1+e.2) := by
  apply Subset.trans _ (s.realizes a)
  intro h hh
  by_cases low : h < 3*X
  · exact mem_union_left _ (mem_union_left _ (mem_range.mpr low))
  by_cases hit : h ∈ (depths X S).image (plan X u)
  · exact mem_union_left _ (mem_union_right _ hit)
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_Ico.mpr
    ⟨le_of_not_gt low,mem_range.mp hh⟩,hit⟩)

#print axioms Scale.paid_unique
#print axioms Scale.paid_all

end Cut.MixOpen
