import Cut.MixClosePrefix

/-!
Run the first list family up to any cutoff r within the opening
range. In particular r may be chosen at the scale of the number
of offers, even for large opening spacing.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree} {B C : Board T} {A : ℕ → Finset T.V} {z : ℕ → T.V → ℤ}
  {j r M S X : ℕ} {marked : Finset Asset}

private theorem first_neighbors (a : Begun B C M S j A marked)
    (o : Opening B M S A z marked) (hj : j ≤ S/10) {x : T.V} (hx : x ∈ A j) :
    ∃ y ∈ B.P, C.neighbors x = {B.p y} ∧ B.p y - z j x = (M:ℤ)-j := by
  obtain ⟨y,hy,edge,pay,only⟩ := o.offer _ hj _ hx
  have eq : near T.R C.P x = {y} := by
    ext v
    rw [mem_earlier,mem_singleton]
    constructor
    · rintro ⟨m,e⟩
      rcases mem_union.mp (a.offers m) with old|new
      · exact only _ old e
      obtain ⟨i,hi,hv⟩ := mem_biUnion.mp new
      exact (o.apart _ hj _ (mem_offerCases.mp hi) _ hx _ hv e).elim
    rintro rfl
    exact ⟨a.old.1 hy,edge⟩
  exact ⟨y,hy,by rw [Board.neighbors,eq,image_singleton,a.old.2 hy],pay⟩

private theorem insert_rise {α : Type*} [DecidableEq α] (s : Finset α) (x : α) :
    Rise s (insert x s) 1 :=
  Rise.of_cover (C := {x}) (by simp) (card_singleton _).le

theorem Begun.advance (a : Begun B C M S j A marked) (h : C.Sound X S M)
    (o : Opening B M S A z marked) (hj : j ≤ S/10) (gap : j < limit M)
    (narrow : 10*S ≤ M) (no : (M:ℤ)-j ∉ C.paid)
    (room : 2*missed B M j < (wins (A j) (offerAsk z j) marked).card)
    (away : Disjoint (A j) B.P) :
    ∃ D, D.Sound X S M ∧ Begun B D M S (j+1) A marked := by
  obtain ⟨x,hx,new,fresh⟩ := a.choose o hj room away
  obtain ⟨y,hy,near,eq⟩ := first_neighbors a o hj hx
  obtain ⟨lo,hi,_⟩ := o.available _ hj _ hx
  have large : 4*(M:ℤ) < 5*((M:ℤ)-j) := by unfold limit at gap; omega
  have cost : distance (z j x) (B.p y) = (M:ℤ)-j := by rw [distance,abs_eq_max_neg]; omega
  have sm : ¬midRange M (z j x) := by
    have := h.1.range _ (a.old.1 hy)
    rw [a.old.2 hy] at this
    unfold midRange
    omega
  have nd : Set.InjOn (distance (z j x)) (C.neighbors x) := by
    rw [near,coe_singleton]
    exact Set.injOn_singleton _ _
  have ok := h.put new lo hi fresh (by rw [near]; simpa [cost] using no) nd
  have ex := Board.put_extends new (z j x)
  have pay : (M:ℤ)-j ∈ (C.put x (z j x)).paid := by
    rw [Board.put_paid new,near,image_singleton,cost]
    simp
  have mid := Board.keep_middle new sm (by rw [near]; simpa [cost] using large) marked
  have next := missed_next a.old no
  refine ⟨_,ok,ex.trans a.old,a.exact.next ex pay,?_,?_,?_,?_,mid.trans a.middle⟩
  · exact insert_subset (mem_union_right _ (mem_biUnion.mpr
      ⟨_,mem_offerCases.mpr hj,hx⟩)) a.offers
  · rw [next]
    exact a.vertices.trans (insert_rise _ _)
  · rw [next,Board.put_labels new]
    exact a.labels.trans (insert_rise _ _)
  · rw [next,Nat.mul_add]
    exact a.spent.trans (Board.put_cost (k := 1) new _ (by rw [near,card_singleton]))

theorem start (h : B.Sound X S M) (o : Opening B M S A z marked) (narrow : 10*S ≤ M)
    (cut : r ≤ S/10) (pay : r ≤ limit M) (many : StartLists B M r A z marked)
    (away : ∀ j ≤ S/10, Disjoint (A j) B.P) :
    ∃ C, C.Sound X S M ∧ Begun B C M S r A marked := by
  induction r with
  | zero =>
    exact ⟨_,h,.refl _,by simp [Board.Through],subset_union_left,.refl _ _,.refl _ _,
      .refl _ _,Subset.rfl⟩
  | succ j ih =>
    obtain ⟨C,c,a⟩ := ih (by omega) (by omega) (fun i hi => many _ (by omega))
    by_cases hd : (M:ℤ)-j ∈ C.paid
    · exact ⟨_,c,a.skip hd⟩
    exact a.advance c o (by omega) (by omega) narrow hd (many j (by omega)) (away _ (by omega))

#print axioms start

end
end Cut.MixClose
