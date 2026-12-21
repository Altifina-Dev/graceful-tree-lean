import Cut.MixCloseLists

/-!
A label and an equal numerical length are distinct resources. In
particular, the middle list permits a neighbor at zero. Excluding
midpoints makes the new lengths pairwise distinct and positive.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {path : Bool} {M d : ℕ} {i : Mid} {z : ℤ}

theorem middle_distinct (ok : z ∈ middleList M i) : Set.InjOn (distance z) i.1 := by
  obtain ⟨_,_,_,_,no⟩ := mem_middleList.mp ok
  intro x hx y hy e
  have ne : z ≠ (x+y)/2 := fun h =>
    no (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,h.symm⟩)
  simp only [distance,abs_eq_max_neg] at e
  omega

theorem middle_length (a : i ∈ middleCases M d) (ok : z ∈ middleList M i) {y : ℤ}
    (hy : y ∈ i.1) : 1 ≤ distance z y ∧ 5*distance z y ≤ 4*(M:ℤ) := by
  obtain ⟨_,_,fit,_,no⟩ := mem_middleList.mp ok
  have ne : z ≠ (y+y)/2 := fun h =>
    no (mem_image.mpr ⟨(y,y),mem_product.mpr ⟨hy,hy⟩,h.symm⟩)
  have := (mem_middleCases.mp a).1 y hy
  unfold midRange at fit
  rw [distance,abs_eq_max_neg]
  omega

theorem middle_load (a : i ∈ middleCases M d) (v : Asset) :
    Dict.load (middleList M i) (middleAsk i) v ≤ middleLoad d := by
  have cap := (mem_middleCases.mp a).2.1
  unfold middleLoad
  cases v with
  | anchor a b => simp [Dict.load,middleAsk]
  | label x =>
    refine (show Dict.load (middleList M i) (middleAsk i) (.label x) ≤ 1 from ?_).trans (by omega)
    apply card_le_one.mpr
    intro s hs t ht
    simp [middleAsk] at hs ht
    exact hs.2.symm.trans ht.2
  | length r =>
    let U := i.1.image (fun y => y+r) ∪ i.1.image (fun y => y-r)
    have size : U.card ≤ d+d :=
      (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans cap) (card_image_le.trans cap))
    refine le_trans (card_le_card ?_) (size.trans (by omega))
    intro s hs
    have m := (mem_filter.mp hs).2
    simp only [middleAsk,mem_insert,reduceCtorEq,false_or,mem_image,Asset.length.injEq] at m
    obtain ⟨y,hy,eq⟩ := m
    simp only [distance,abs_eq_max_neg] at eq
    by_cases h : s < y
    · exact mem_union_right _ (mem_image.mpr ⟨y,hy,by omega⟩)
    exact mem_union_left _ (mem_image.mpr ⟨y,hy,by omega⟩)

theorem middle_compatible (path : Bool) (i : Mid) (z : ℤ) :
    Dict.Compatible (middleAsk i z) (MixMark.claim path) := by
  intro a ha b hb ne
  simp only [middleAsk,mem_insert,mem_image] at ha hb
  rcases ha with rfl|⟨x,_,rfl⟩ <;> rcases hb with rfl|⟨y,_,rfl⟩ <;>
    simp [MixMark.claim] at ne ⊢
  exact Ne.symm ne

theorem middle_valid (path : Bool) (m : 1 ≤ M) (a : i ∈ middleCases M d) :
    ValidList path M (middleLoad d) (middleList M i) (middleAsk i) := by
  refine ⟨middle_load a,fun z hz => ⟨?_,middle_compatible path i z,?_⟩⟩
  · have size := (mem_middleCases.mp a).2.1
    refine (card_insert_le _ _).trans ?_
    have le := card_image_le (s := i.1) (f := fun y => Asset.length (distance z y))
    unfold middleLoad
    omega
  · intro v hv
    rcases mem_insert.mp hv with rfl|k
    · have h := (mem_middleList.mp hz).2.2.1
      unfold midRange at h
      cases path <;> simp [Asset.Allowed,Initial] <;> omega
    obtain ⟨y,hy,rfl⟩ := mem_image.mp k
    exact ⟨middle_length a hz hy,trivial⟩

#print axioms middle_valid

end
end Cut.MixClose
