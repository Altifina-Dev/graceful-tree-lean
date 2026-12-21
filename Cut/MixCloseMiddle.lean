import Cut.MixCloseLongRun

/-!
Choose a middle label of prescribed parity after excluding the
marked labels and lengths used so far. The cost is one plus the
number of earlier neighbors.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

def MiddleLists (M d cap : ℕ) (marked : Finset Asset) :=
  ∀ i ∈ middleCases M d,
    middleLoad d * cap < (wins (middleList M i) (middleAsk i) marked).card

variable {T : Tree} {B C : Board T} {x : T.V}
  {X S M k d cap : ℕ} {marked : Finset Asset}

theorem Rise.middle {n : ℕ} (a : Rise B.used C.used n) (M : ℕ) (marked : Finset Asset) :
    (C.midSpent M marked).card ≤ (B.midSpent M marked).card + n :=
  ((a.restrict_inter _).restrict _).card

theorem Rise.spending {n : ℕ} (a : Rise B.used C.used n) (marked : Finset Asset) :
    (C.spent marked).card ≤ (B.spent marked).card + n := (a.restrict_inter _).card

theorem Board.midSpent_le (B : Board T) (M : ℕ) (marked : Finset Asset) :
    (B.midSpent M marked).card ≤ (B.spent marked).card := card_filter_le ..

theorem middle_pick (h : B.Sound X S M) (m : 1 ≤ M) (narrow : 10*S ≤ M)
    (new : x ∉ B.P) (adj : (near T.R B.P x).card ≤ k) (le : k ≤ d)
    {bit : ℤ} (par : bit = 0 ∨ bit = 1)
    (small : (B.midSpent M marked).card ≤ cap) (many : MiddleLists M d cap marked) :
    ∃ z, z%2 = bit ∧ (B.put x z).Sound X S M ∧ Rise B.used (B.put x z).used (k+1) := by
  let i : Mid := (B.neighbors x,bit)
  have size : (B.neighbors x).card ≤ k := card_image_le.trans adj
  have fit : i ∈ middleCases M d := by
    refine mem_middleCases.mpr ⟨?_,size.trans le,par⟩
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have := h.1.range _ (mem_earlier.mp hv).1
    have := h.1.shift
    omega
  have room := (Nat.mul_le_mul_left _ small).trans_lt (many _ fit)
  obtain ⟨z,hz,ok,clear⟩ := (middle_valid false m fit).choose room
  have free (u : Asset) (hu : u ∈ middleAsk i z) (center : centerHit M u) : u ∉ B.used :=
    fun hu' => disjoint_left.mp clear hu (mem_filter.mpr ⟨mem_inter.mpr ⟨hu',ok hu⟩,center⟩)
  obtain ⟨lo,hi,mid,b,_⟩ := mem_middleList.mp hz
  have fresh : z ∉ B.labels := fun label =>
    free _ (mem_insert_self ..) mid (mem_used.mpr (.inl ⟨z,label,rfl⟩))
  have distinct (y) (hy : y ∈ B.neighbors x) : distance z y ∉ B.paid :=
    fun payment => free _ (mem_insert_of_mem (mem_image_of_mem _ hy)) (middle_length fit hz hy).2
      (mem_used.mpr (.inr ⟨_,payment,rfl⟩))
  exact ⟨z,b,h.put new lo hi fresh distinct (middle_distinct hz),Board.put_cost new _ size⟩

#print axioms middle_pick

end
end Cut.MixClose
