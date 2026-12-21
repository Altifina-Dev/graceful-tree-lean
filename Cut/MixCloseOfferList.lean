import Cut.MixCloseLists

/-!
The opening offers have distinct labels within each list. The
proposed label is at the low end and only a mark for this one label
is needed. The witness neighbor remains unique after selection.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

def offerCases (S : ℕ) := range (S/10+1)

def offerAsk {α : Type*} (z : ℕ → α → ℤ) (j : ℕ) (v : α) : Finset Asset :=
  {.label (z j v)}

theorem mem_offerCases {j S : ℕ} : j ∈ offerCases S ↔ j ≤ S/10 := by
  rw [offerCases,mem_range]
  omega

theorem offerCases_size (S M : ℕ) (h : 10*S ≤ M) (m : 1 ≤ M) :
    (offerCases S).card ≤ 2*M := by
  rw [offerCases,card_range]
  omega

variable {T : Tree} {B C : Board T} {A : ℕ → Finset T.V} {z : ℕ → T.V → ℤ}
  {j X S M L : ℕ} {marked : Finset Asset}

theorem offer_valid (path : Bool) (a : Menu T B.P B.p M S L A z)
    (zero : 0 ∈ B.labels) (m : j ∈ offerCases S) :
    ValidList path M 1 (A j) (offerAsk z j) := by
  have bound := mem_offerCases.mp m
  constructor
  · intro asset
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨px,hit⟩ := mem_filter.mp hx
    obtain ⟨py,same⟩ := mem_filter.mp hy
    exact a.distinct _ bound px py (Asset.label.inj
      ((mem_singleton.mp hit).symm.trans (mem_singleton.mp same)))
  · intro v hv
    obtain ⟨lo,hi,no⟩ := a.available j bound v hv
    have ne : z j v ≠ 0 := by intro e; exact no (e.symm ▸ zero)
    refine ⟨(card_singleton _).le,?_,?_⟩
    · intro u hu w hw h
      exact (h ((mem_singleton.mp hu).trans (mem_singleton.mp hw).symm)).elim
    intro w hw
    rw [mem_singleton.mp hw]
    cases path <;> simp [Asset.Allowed,Initial] <;> omega

structure Opening (B : Board T) (M S : ℕ) (A : ℕ → Finset T.V)
    (z : ℕ → T.V → ℤ) (marked : Finset Asset) : Prop where
  apart : ∀ i ≤ S/10, ∀ j ≤ S/10, ∀ x ∈ A i, ∀ y ∈ A j, ¬ T.G.Adj x y
  distinct : ∀ j ≤ S/10, Set.InjOn (z j) (A j)
  available : ∀ j ≤ S/10, ∀ v ∈ A j, 0 ≤ z j v ∧ z j v ≤ M ∧
    (Asset.label (z j v) ∈ marked → z j v ∉ B.labels)
  offer : ∀ j ≤ S/10, ∀ v ∈ A j, ∃ y ∈ B.P, T.G.Adj v y ∧
    B.p y - z j v = (M : ℤ)-j ∧ ∀ x ∈ B.P, T.G.Adj v x → x = y

theorem opening (a : Menu T B.P B.p M S L A z) (ext : C.Extends B)
    (miss : ∀ x ∈ C.P, Asset.label (C.p x) ∈ marked → x ∈ B.P)
    (same : ∀ j ≤ S/10, ∀ v ∈ A j, ∀ x ∈ C.P, T.G.Adj v x → x ∈ B.P) :
    Opening C M S A z marked := by
  refine ⟨a.apart,a.distinct,?_,?_⟩
  · intro j hj v hv
    obtain ⟨lo,hi,no⟩ := a.available j hj v hv
    refine ⟨lo,hi,fun m h => ?_⟩
    obtain ⟨x,hx,e⟩ := mem_image.mp h
    have old := miss x hx (by rwa [e])
    exact no (mem_image.mpr ⟨_,old,(ext.2 old).symm.trans e⟩)
  intro j hj v hv
  obtain ⟨y,hy,edge,p,only⟩ := a.offer j hj v hv
  exact ⟨y,ext.1 hy,edge,by rwa [ext.2 hy],fun x hx adj =>
    only x (same j hj v hv x hx adj) adj⟩

#print axioms offer_valid
#print axioms opening

end
end Cut.MixClose
