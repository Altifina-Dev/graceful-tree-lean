import Cut.MixCloseSparse

/-!
Translate the two prefix comparisons to the sizes of the forbidden
sets. These comparisons use actual charged lengths and actual
anchors at the first endpoints of pending windows.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree}

def before (M j : ℕ) := Ioc ((M:ℤ)-j) (M:ℤ)

def firstPaid (B : Board T) (M j : ℕ) := B.paid ∩ before M j

def firstHeads (B : Board T) (path : Bool) (W : Finset (Window T)) (j : ℕ) :=
  W.filter (fun w => path = false ∧ B.p w.a < j)

variable {B F : Board T} {path : Bool} {W : Finset (Window T)} {X S M b G : ℕ}
    {marked : Finset Asset}

theorem mem_before {j : ℕ} {d : ℤ} :
    d ∈ before M j ↔ (M:ℤ)-j < d ∧ d ≤ M := mem_Ioc

theorem missed_count (B : Board T) (M j : ℕ) :
    missed B M j + (firstPaid B M j).card = j := by
  let f (i : ℕ) := (M:ℤ)-i
  let P (i : ℕ) := (M:ℤ)-i ∈ B.paid
  have inj : Function.Injective f := by intro x y e; unfold f at e; omega
  have eq : ((range j).filter P).image f = firstPaid B M j := by
    ext d
    rw [mem_image,firstPaid,mem_inter,mem_before]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨m,h⟩ := mem_filter.mp hi
      have := mem_range.mp m
      exact ⟨h,by unfold f; omega⟩
    rintro ⟨paid,l,u⟩
    have e : f ((M-d).toNat) = d := by unfold f; omega
    exact ⟨_,mem_filter.mpr ⟨mem_range.mpr (by omega),show f _ ∈ B.paid by rwa [e]⟩,e⟩
  rw [← eq,card_image_of_injective _ inj,Nat.add_comm]
  exact ((range j).filter_card_add_filter_neg_card_eq_card P).trans (card_range _)

theorem Pending.count_heads (a : Pending B path W) (h : B.Sound X S M)
    (marks : anchors B path W ⊆ marked) (j : ℕ) :
    (absentHeads B path W j marked).card + (firstHeads B path W j).card =
      (marked.filter (lowHead path j)).card := by
  have sub := filter_subset_filter (lowHead path j) marks
  have eq : (anchors B path W).filter (lowHead path j) =
      anchors B path (firstHeads B path W j) := by
    ext v
    rw [mem_filter,anchors,anchors,mem_image,mem_image]
    constructor
    · rintro ⟨⟨w,hw,rfl⟩,low⟩
      exact ⟨_,mem_filter.mpr ⟨hw,low⟩,rfl⟩
    rintro ⟨w,hw,rfl⟩
    exact ⟨⟨_,(mem_filter.mp hw).1,rfl⟩,(mem_filter.mp hw).2⟩
  have size := card_sdiff_add_card_eq_card sub
  rw [eq,(a.sub (show firstHeads B path W j ⊆ W from filter_subset ..)).size h] at size
  refine Eq.trans ?_ size
  congr 2
  rw [← eq]
  ext v
  simp only [absentHeads,mem_filter,mem_sdiff]
  tauto

theorem Clean.blocked (c : Clean F B marked) (legal : Legal path M marked.toList)
    (s : Sparse T F.P F.p M G b) (W : Finset (Window T)) (j : ℕ) :
    (blocked B path W M j marked).card ≤
      3*b + 32*(j/G+1) + (absentHeads B path W j marked).card :=
  (card_union_le _ _).trans (Nat.add_le_add_right (c.strips legal s j) _)

#print axioms Pending.count_heads
#print axioms missed_count

end
end Cut.MixClose
