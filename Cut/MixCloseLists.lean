import Cut.MixCloseFinish

/-!
A successful candidate asks only for marked assets. Spending one
of these assets can destroy at most its load in the list. The
middle lists are indexed by a neighbor set and a parity bit.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

def wins {α : Type*} (U : Finset α) (g : α → Finset Asset) (marked : Finset Asset) :=
  U.filter (fun i => g i ⊆ marked)

def ValidList {α : Type*} (path : Bool) (M h : ℕ) (U : Finset α) (g : α → Finset Asset) :=
  (∀ a, Dict.load U g a ≤ h) ∧ ∀ i ∈ U, (g i).card ≤ h ∧ Dict.Compatible (g i) (MixMark.claim path) ∧
    ∀ a ∈ g i, a.Allowed path M ∧ Initial path a

theorem ValidList.choose {α : Type*} {path : Bool} {M h : ℕ} {U : Finset α}
    {g : α → Finset Asset} {marked spent : Finset Asset} (valid : ValidList path M h U g)
    (room : h*spent.card < (wins U g marked).card) :
    ∃ i ∈ U, g i ⊆ marked ∧ Disjoint (g i) spent := by
  have loss (a : Asset) : Dict.load (wins U g marked) g a ≤ h :=
    le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) (valid.1 a)
  obtain ⟨i,m,_,d⟩ := Dict.avoid loss spent ∅ (by simpa [Nat.mul_comm] using room)
  exact ⟨i,(mem_filter.mp m).1,(mem_filter.mp m).2,d⟩

abbrev Mid := Finset ℤ × ℤ

def band (M : ℕ) := Icc (-((M:ℤ)/10)) ((M:ℤ)+M/10)

def middleCases (M d : ℕ) := shortSets (band M) d ×ˢ ({0,1} : Finset ℤ)

def Mid.center (i : Mid) :=
  (i.1 ×ˢ i.1).image (fun p => (p.1+p.2)/2)

def midRange (M : ℕ) (z : ℤ) := 2*(M:ℤ) ≤ 5*z ∧ 5*z ≤ 3*(M:ℤ)

def middleList (M : ℕ) (i : Mid) :=
  ((Icc 0 (M:ℤ)).filter (fun z => midRange M z ∧ z%2 = i.2)) \ Mid.center i

def middleAsk (i : Mid) (z : ℤ) :=
  insert (Asset.label z) (i.1.image (fun y => Asset.length (distance z y)))

def middleLoad (d : ℕ) := 2*d+1

variable {M d : ℕ} {i : Mid} {z : ℤ}

theorem mem_middleCases : i ∈ middleCases M d ↔
    (∀ y ∈ i.1, -(M:ℤ) ≤ 10*y ∧ 10*y ≤ 11*(M:ℤ)) ∧ i.1.card ≤ d ∧
    (i.2 = 0 ∨ i.2 = 1) := by
  rw [middleCases,mem_product,mem_shortSets,mem_insert,mem_singleton,and_assoc]
  have eq : i.1 ⊆ band M ↔ ∀ y ∈ i.1, -(M:ℤ) ≤ 10*y ∧ 10*y ≤ 11*(M:ℤ) := by
    constructor
    · intro a y hy
      have := mem_Icc.mp (a hy)
      omega
    · intro a y hy
      have := a _ hy
      exact mem_Icc.mpr (by omega)
  rw [eq]

theorem middleCases_size (h : 1 ≤ M) (d : ℕ) :
    (middleCases M d).card ≤ (5*M)^(d+1) := by
  have size : (band M).card+1 ≤ 5*M := by
    rw [band,Int.card_Icc]
    omega
  rw [middleCases,card_product,show ({0,1} : Finset ℤ).card = 2 by decide,pow_succ]
  exact Nat.mul_le_mul ((shortSets_size _ _).trans (Nat.pow_le_pow_left size d)) (by omega)

theorem mem_middleList : z ∈ middleList M i ↔
    0 ≤ z ∧ z ≤ M ∧ midRange M z ∧ z%2 = i.2 ∧ z ∉ Mid.center i := by
  rw [middleList,mem_sdiff,mem_filter,mem_Icc]
  tauto

theorem middleList_size (h : 100*(d*d+1) ≤ M) (a : i ∈ middleCases M d) :
    M ≤ 20*(middleList M i).card := by
  obtain ⟨_,cap,bit⟩ := mem_middleCases.mp a
  let f (s : ℤ) := 2*((M:ℤ)/5+1+s)+i.2
  have inj : Function.Injective f := by intro x y e; unfold f at e; omega
  let A := (Icc 0 (M:ℤ)).filter (fun z => midRange M z ∧ z%2 = i.2)
  have sub : (Icc 0 ((M:ℤ)/12)).image f ⊆ A := by
    refine image_subset_iff.mpr (fun x hx => ?_)
    have := mem_Icc.mp hx
    simp only [A,mem_filter,mem_Icc,midRange,f]
    omega
  have low := card_le_card sub
  rw [card_image_of_injective _ inj,Int.card_Icc] at low
  have high : (Mid.center i).card ≤ d*d :=
    card_image_le.trans ((card_product _ _).trans_le (Nat.mul_le_mul cap cap))
  have := le_card_sdiff (Mid.center i) A
  change M ≤ 20*(A \ Mid.center i).card
  omega

#print axioms middleList_size

end
end Cut.MixClose
