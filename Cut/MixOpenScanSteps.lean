import Cut.MixOpenScanClaim

/-!
Insert one new payment at a time. When the scanned right depth
was already assigned to an earlier payment, it is covered at the
cost of one more separately paid deficit.
-/

namespace Cut.MixOpen.Scan
open Finset
open scoped Classical

structure Complete (E : Finset Pair) (h : ℕ) : Prop where
  paid : E.image total = range h
  unique : Set.InjOn total E

variable {L G X x y h : ℕ} {B : Finset ℕ} {E : Finset Pair} {r : ℕ → ℕ}

theorem Complete.put (c : Complete E h) (e : Pair) (v : total e = h) :
    Complete (insert e E) (h+1) := by
  have before (u) (m : u ∈ E) : total u < h :=
    mem_range.mp (c.paid ▸ mem_image_of_mem total m)
  constructor
  · rw [image_insert,c.paid,v,range_add_one]
  intro a ha b hb eq
  rcases mem_insert.mp ha with rfl|u <;> rcases mem_insert.mp hb with rfl|w
  · rfl
  · have := before _ w
    omega
  · have := before _ u
    omega
  exact c.unique u w eq

theorem State.complete (s : State L G B x y E r) :
    Complete (path L x r ∪ E) (x+y) := ⟨s.paid,s.unique⟩

theorem State.used (s : State L G B x y E r) {j : ℕ} (a : j ∈ entries x r) : j < y := by
  obtain ⟨i,m,rfl⟩ := mem_image.mp a
  have h := mem_range.mp m
  have := s.old i h
  omega

theorem State.skip (s : State L G B x y E r) (d : Supply L G X B) (hx : x < X)
    (occupied : y ∈ targets E) : ∃ J, State L G B x (y+1) J r := by
  obtain ⟨e,price,later,c⟩ := s.new_claim d hx (.inl occupied) le_rfl (Nat.le_succ _)
  have pay : Complete (path L x r ∪ insert e E) (x+(y+1)) := by
    rw [union_insert]
    exact s.complete.put e price
  refine ⟨_,⟨c,?_,?_,s.order,?_,?_,pay.paid,pay.unique,?_⟩⟩
  · exact s.ahead.trans (Nat.le_succ _)
  · intro i hi
    have := s.old i hi
    omega
  · rw [range_add_one]
    have sub : targets E ⊆ targets (insert e E) := image_mono _ (subset_insert _ _)
    exact insert_subset (mem_union_right _ (sub occupied))
      (s.fill.trans (union_subset_union Subset.rfl sub))
  · rw [targets,image_insert]
    apply disjoint_left.mpr
    intro w m g
    rcases mem_insert.mp g with rfl|a
    · have := s.used m
      omega
    exact disjoint_left.mp s.fresh m a
  have := s.count
  have := s.ahead
  exact (card_insert_le _ _).trans (by omega)

theorem entries_succ (x y : ℕ) (r : ℕ → ℕ) :
    entries (x+1) (Function.update r x y) = insert y (entries x r) := by
  have eq : (range x).image (Function.update r x y) = (range x).image r :=
    image_congr (fun _ m => Function.update_of_ne (mem_range.mp m).ne _ _)
  rw [entries,range_add_one,image_insert,eq,Function.update_self]
  rfl

theorem path_succ (L x y : ℕ) (r : ℕ → ℕ) :
    path L (x+1) (Function.update r x y) = atLeft L x y ∪ path L x r := by
  unfold path
  rw [range_add_one,biUnion_insert,Function.update_self]
  apply congrArg (atLeft L x y ∪ ·)
  ext e
  rw [mem_biUnion,mem_biUnion]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  rw [Function.update_of_ne (mem_range.mp hi).ne]

theorem State.take (s : State L G B x y E r)
    {J : Finset Pair} (c : Claims L G B J)
    (sub : targets E ⊆ targets J)
    (clear : ∀ t ∈ targets J, t ≤ y → t ∈ targets E) (free : y ∉ targets E)
    (cost : Complete (atLeft L x y ∪ path L x r ∪ J) (x+y+2))
    (count : J.card ≤ (x+1)/L + (y-x)) :
    State L G B (x+1) (y+1) J (Function.update r x y) := by
  have cmp := s.ahead
  have stamped : Complete (path L (x+1) (Function.update r x y) ∪ J) (x+1+(y+1)) := by
    rw [path_succ,show x+1+(y+1) = x+y+2 by omega]
    exact cost
  refine ⟨c,by omega,?_,?_,?_,?_,stamped.paid,stamped.unique,by omega⟩
  · intro i hi
    by_cases eq : i = x
    · rw [eq,Function.update_self]
      omega
    rw [Function.update_of_ne eq]
    have := s.old i (by omega)
    omega
  · intro i j ij end_
    rw [Function.update_of_ne (by omega : i ≠ x)]
    by_cases eq : j = x
    · rw [eq,Function.update_self]
      have := s.old i (by omega)
      omega
    rw [Function.update_of_ne eq]
    exact s.order i j ij (by omega)
  · rw [range_add_one,entries_succ]
    exact insert_subset (mem_union_left _ (mem_insert_self _ _))
      (s.fill.trans (union_subset_union (subset_insert _ _) sub))
  rw [entries_succ]
  apply disjoint_left.mpr
  intro t ht m
  rcases mem_insert.mp ht with rfl|a
  · exact free (clear _ m le_rfl)
  exact disjoint_left.mp s.fresh a (clear _ m (s.used a).le)

#print axioms State.skip
#print axioms State.take

end Cut.MixOpen.Scan
