import Cut.MixCloseSpend

/-!
Repair missing lengths in decreasing order. All the expenditure
bounds use the number originally missing before the current index.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree}

def missed (B : Board T) (M r : ℕ) :=
  ((range r).filter (fun j : ℕ => (M:ℤ)-j ∉ B.paid)).card

def Board.Through (B : Board T) (M r : ℕ) :=
  ∀ j < r, (M:ℤ)-j ∈ B.paid

def StartLists (B : Board T) (M r : ℕ) (A : ℕ → Finset T.V) (z : ℕ → T.V → ℤ)
    (marked : Finset Asset) :=
  ∀ j < r, 2*missed B M j < (wins (A j) (offerAsk z j) marked).card

structure Begun (B C : Board T) (M S j : ℕ) (A : ℕ → Finset T.V)
    (marked : Finset Asset) : Prop where
  old : C.Extends B
  exact : C.Through M j
  offers : C.P ⊆ B.P ∪ allOffers S A
  vertices : Rise B.P C.P (missed B M j)
  labels : Rise B.labels C.labels (missed B M j)
  spent : Rise B.used C.used (2*missed B M j)
  middle : C.midSpent M marked ⊆ B.midSpent M marked

variable {B C : Board T} {A : ℕ → Finset T.V} {z : ℕ → T.V → ℤ}
  {j r M S : ℕ} {marked : Finset Asset}

theorem missed_mono (B : Board T) (M : ℕ) (le : j ≤ r) : missed B M j ≤ missed B M r :=
  card_le_card (filter_subset_filter _ (range_mono le))

theorem missed_next (ext : C.Extends B) (no : (M:ℤ)-j ∉ C.paid) :
    missed B M (j+1) = missed B M j + 1 := by
  have out : (M:ℤ)-j ∉ B.paid := fun m => no (ext.paid m)
  rw [missed,range_add_one,filter_insert,if_pos out,card_insert_of_notMem]
  · rfl
  simp

theorem Board.Through.next (a : B.Through M j) (ext : C.Extends B)
    (yes : (M:ℤ)-j ∈ C.paid) : C.Through M (j+1) := by
  intro i hi
  by_cases eq : i = j
  · exact eq.symm ▸ yes
  exact ext.paid (a i (by omega))

theorem Board.Through.long (a : B.Through M (limit M)) : B.Long M := by
  intro d hi lo
  have key := a ((M-d).toNat) (by unfold limit; omega)
  rwa [show (M:ℤ)-((M-d).toNat:ℤ) = d by omega] at key

theorem Begun.skip (a : Begun B C M S j A marked) (yes : (M:ℤ)-j ∈ C.paid) :
    Begun B C M S (j+1) A marked :=
  ⟨a.old,a.exact.next (.refl _) yes,a.offers,a.vertices.mono (missed_mono _ _ (by omega)),
    a.labels.mono (missed_mono _ _ (by omega)),
    a.spent.mono (Nat.mul_le_mul_left _ (missed_mono _ _ (by omega))),a.middle⟩

theorem Begun.choose (a : Begun B C M S j A marked)
    (o : Opening B M S A z marked) (hj : j ≤ S/10)
    (room : 2*missed B M j < (wins (A j) (offerAsk z j) marked).card)
    (away : Disjoint (A j) B.P) :
    ∃ x ∈ A j, x ∉ C.P ∧ z j x ∉ C.labels := by
  let U := wins (A j) (offerAsk z j) marked
  let D := U.filter (fun x => z j x ∈ C.labels)
  have size : D.card ≤ missed B M j := by
    have d : D ⊆ A j := (filter_subset _ _).trans (filter_subset _ _)
    have inj : Set.InjOn (z j) D := fun _ h _ g => o.distinct j hj (d h) (d g)
    rw [← card_image_of_injOn inj]
    refine le_trans (card_le_card ?_) a.labels
    refine image_subset_iff.mpr ?_
    intro x hx
    obtain ⟨m,h⟩ := mem_filter.mp hx
    have hit : Asset.label (z j x) ∈ marked := (mem_filter.mp m).2 (mem_singleton_self _)
    exact mem_sdiff.mpr ⟨h,(o.available _ hj x (d hx)).2.2 hit⟩
  have count : ((C.P \ B.P) ∪ D).card < U.card :=
    (card_union_le _ _).trans_lt ((Nat.add_le_add a.vertices size).trans_lt (by
      rw [← two_mul]
      exact room))
  obtain ⟨x,hx,no⟩ := exists_mem_notMem_of_card_lt_card count
  have m := (mem_filter.mp hx).1
  refine ⟨x,m,fun h => no (mem_union_left _ (mem_sdiff.mpr ⟨h,disjoint_left.mp away m⟩)),
    fun h => no (mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))⟩

#print axioms Begun.choose

end
end Cut.MixClose
