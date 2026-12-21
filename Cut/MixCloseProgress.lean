import Cut.MixCloseLongChoose

/-!
Maintain the original prefix budget while reducing the set of
pending windows. Removing one window can lose at most its own
anchor, and a new path placement uses five numerical assets.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree}

def LongLists (B : Board T) (path : Bool) (W : Finset (Window T))
    (M r : ℕ) (marked : Finset Asset) :=
  ∀ i ∈ longCases path M, r ≤ i.1 →
    2*((blocked B path W M i.1 marked).card + 6*missed B M i.1) <
      (Success path M i marked).card

structure Progress (B C : Board T) (path : Bool) (W F : Finset (Window T))
    (M S j : ℕ) (A : ℕ → Finset T.V) (marked : Finset Asset) : Prop where
  old : C.Extends B
  exact : C.Through M j
  cover : B.P ∪ holes path W ⊆ C.P ∪ holes path F
  inside : C.P ⊆ B.P ∪ holes path W ∪ allOffers S A
  pending : Pending C path F
  sub : F ⊆ W
  lost : W.card ≤ F.card + missed B M j
  spent : Rise B.used C.used (5*missed B M j)
  middle : path = false → C.midSpent M marked ⊆ B.midSpent M marked

variable {B C D : Board T} {A : ℕ → Finset T.V} {path : Bool} {W F : Finset (Window T)}
  {w : Window T} {X S M j r : ℕ} {marked : Finset Asset}

theorem Pending.anchors_sub (p : Pending B path W) (old : C.Extends B) (sub : F ⊆ W) :
    anchors C path F ⊆ anchors B path W := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  rw [(p.waiting v (sub hv)).anchor_eq old]
  exact mem_image_of_mem _ (sub hv)

theorem Progress.bound (a : Progress B C path W F M S j A marked)
    (p : Pending B path W) (h : B.Sound X S M) (c : C.Sound X S M) :
    (blocked C path F M j marked).card ≤ (blocked B path W M j marked).card +
      6*missed B M j := by
  have rise : Rise (B.endSpent M j marked) (C.endSpent M j marked) (5*missed B M j) :=
    (a.spent.restrict_inter _).restrict _
  have missing : (anchors B path W \ anchors C path F).card ≤ missed B M j := by
    rw [card_sdiff_of_subset (p.anchors_sub a.old a.sub),p.size h,a.pending.size c]
    have := a.lost
    omega
  apply Rise.card
  refine Rise.of_cover ?_ ((card_union_le _ _).trans
    ((Nat.add_le_add rise missing).trans (by omega)))
  intro u hu
  rcases mem_union.mp hu with left|right
  · by_cases old : u ∈ B.endSpent M j marked
    · exact mem_union_left _ (mem_union_left _ old)
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨left,old⟩))
  obtain ⟨m,low⟩ := mem_filter.mp right
  obtain ⟨hit,no⟩ := mem_sdiff.mp m
  by_cases used : u ∈ anchors B path W
  · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨used,no⟩))
  exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hit,used⟩,low⟩))

theorem Progress.skip (a : Progress B C path W F M S j A marked) (hit : (M:ℤ)-j ∈ C.paid) :
    Progress B C path W F M S (j+1) A marked := by
  have := missed_mono B M (show j ≤ j+1 by omega)
  exact ⟨a.old,a.exact.next (.refl _) hit,a.cover,a.inside,a.pending,a.sub,
    a.lost.trans (Nat.add_le_add_left this _),a.spent.mono (by omega),a.middle⟩


theorem Progress.step (a : Progress B C path W F M S j A marked) (hw : w ∈ F)
    (step : LongStep C D path w X S M j marked) (no : (M:ℤ)-j ∉ C.paid) :
    Progress B D path W (F.erase w) M S (j+1) A marked := by
  have next := missed_next a.old no
  refine ⟨step.old.trans a.old,a.exact.next step.old step.paid,?_,?_,
    a.pending.shrink hw step.add,(erase_subset w F).trans a.sub,?_,?_,
    fun hp => (step.middle hp).trans (a.middle hp)⟩
  · rw [step.add,union_assoc,← holes_insert,insert_erase hw]
    exact a.cover
  · rw [step.add]
    exact union_subset a.inside (fun _ hx => mem_union_left _ (mem_union_right _
      (mem_holes.mpr ⟨_,a.sub hw,hx⟩)))
  · rw [card_erase_of_mem hw,next]
    have := a.lost
    omega
  · rw [next,Nat.mul_add]
    exact a.spent.trans step.spent

#print axioms Progress.step
#print axioms Progress.bound

end
end Cut.MixClose
