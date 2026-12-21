import Cut.MixOpenScanSteps

/-!
The potential 3X−x−y decreases on both types of step. At a free
right depth the two consecutive deficits are paid by the path,
unless the second one is a path boundary.
-/

namespace Cut.MixOpen.Scan
open Finset
open scoped Classical

variable {L G X x y : ℕ} {B : Finset ℕ} {E : Finset Pair} {r : ℕ → ℕ}

theorem State.advance (s : State L G B x y E r) (d : Supply L G X B) (hx : x < X)
    (free : y ∉ targets E) :
    ∃ J, State L G B (x+1) (y+1) J (Function.update r x y) := by
  have one := s.complete.put (x,y) rfl
  by_cases turn : (x+1)%L = 0
  · obtain ⟨e,price,later,c⟩ :=
      s.new_claim d hx (.inr turn) (Nat.le_succ (x+y)) le_rfl
    refine ⟨_,s.take c (image_mono _ (subset_insert _ _)) ?_ free ?_ ?_⟩
    · intro t m le
      rw [targets,image_insert] at m
      rcases mem_insert.mp m with rfl|a
      · omega
      exact a
    · have eq : atLeft L x y ∪ path L x r ∪ insert e E =
          insert e (insert (x,y) (path L x r ∪ E)) := by
        ext t
        simp only [atLeft,if_pos turn,mem_union,mem_singleton,mem_insert]
        tauto
      rw [eq]
      exact one.put e price
    exact (card_insert_le _ _).trans (by have := boundary turn; have := s.count; omega)
  refine ⟨E,s.take s.toClaims Subset.rfl (fun _ m _ => m) free ?_ ?_⟩
  · have eq : atLeft L x y ∪ path L x r ∪ E =
        insert (x+1,y) (insert (x,y) (path L x r ∪ E)) := by
      ext t
      simp only [atLeft,if_neg turn,mem_union,mem_singleton,mem_insert]
      tauto
    rw [eq]
    exact one.put (x+1,y) (by change x+1+y = _; omega)
  exact s.count.trans (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _)

theorem State.finish {x y : ℕ} {E : Finset Pair} {r : ℕ → ℕ} (s : State L G B x y E r) (d : Supply L G X B) (hx : x ≤ X) :
    ∃ Y J t, State L G B X Y J t := by
  by_cases done : x = X
  · subst x
    exact ⟨_,_,_,s⟩
  have sm : x < X := by omega
  have below := s.room d.large sm
  by_cases yes : y ∈ targets E
  · obtain ⟨J,g⟩ := s.skip d sm yes
    exact State.finish g d hx
  obtain ⟨J,g⟩ := s.advance d sm yes
  exact State.finish g d sm
termination_by 3*X-(x+y)
decreasing_by all_goals omega

theorem run (d : Supply L G X B) : ∃ Y E r, State L G B X Y E r :=
  (State.start L G B).finish d (Nat.zero_le _)

theorem State.diagram {H : Finset ℕ} (s : State L G B X y E r) (d : Supply L G X B)
    (blocks : X%L = 0) (bound : ∀ z ∈ H, z ≤ 2*(X+y)) :
    Diagram X (X+y) (range X ∪ H) (entries X r ∪ targets E) (path L X r ∪ E) := by
  refine ⟨by omega,?_,?_,subset_union_left,?_,?_,s.unique,?_⟩
  · intro i hi
    rcases mem_union.mp hi with m|m
    · have := mem_range.mp m
      omega
    exact bound _ m
  · intro j hj
    rcases mem_union.mp hj with m|m
    · have := s.used m
      omega
    obtain ⟨e,h,rfl⟩ := mem_target.mp m
    have := s.before h
    unfold total at this
    omega
  · rw [Nat.add_sub_cancel_left]
    exact s.fill
  · intro e he
    rcases mem_union.mp he with m|m
    · obtain ⟨x,hx,z⟩ := mem_biUnion.mp m
      have u := mem_range.mp hx
      have v : r x ∈ entries X r ∪ targets E := mem_union_left _ (mem_image_of_mem _ hx)
      unfold atLeft at z
      split at z
      · rw [mem_singleton.mp z]
        exact mem_product.mpr ⟨mem_union_left _ hx,v⟩
      next ne =>
        rcases mem_insert.mp z with rfl|a
        · exact mem_product.mpr ⟨mem_union_left _ hx,v⟩
        rw [mem_singleton.mp a]
        have low : x+1 < X := by
          by_contra! h
          rw [show x+1 = X by omega] at ne
          contradiction
        exact mem_product.mpr ⟨mem_union_left _ (mem_range.mpr low),v⟩
    exact mem_product.mpr ⟨mem_union_left _ (d.sub (s.branches _ m)),
      mem_union_right _ (mem_image_of_mem _ m)⟩
  change range (X+y) ⊆ (path L X r ∪ E).image total
  rw [s.paid]

#print axioms run
#print axioms State.diagram

end Cut.MixOpen.Scan
