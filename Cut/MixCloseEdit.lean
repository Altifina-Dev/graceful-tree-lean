import Cut.MixCloseRows

/-!
The edit distance is controlled by missing anchors, marked labels
and fees already used, and one error in the total number of marks.
Individual new labels and lengths need no separate estimates.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

def isHead : Asset → Bool
  | .anchor _ _ => true
  | _ => false

def heads (marked : Finset Asset) := marked.filter (fun v => isHead v)

def width (path : Bool) := 1 + arity path + steps path

variable {T : Tree}

def Board.used (B : Board T) :=
  B.labels.image Asset.label ∪ B.paid.image Asset.length

def Board.spent (B : Board T) (marked : Finset Asset) := B.used ∩ marked

variable {B : Board T} {path : Bool} {W : Finset (Window T)} {X S M : ℕ}
  {marked : Finset Asset} {e b : ℕ}

theorem mem_used {z : Asset} :
    z ∈ B.used ↔ (∃ x ∈ B.labels, Asset.label x = z) ∨ ∃ d ∈ B.paid, Asset.length d = z := by
  rw [Board.used,mem_union,mem_image,mem_image]

theorem anchors_heads (h : anchors B path W ⊆ marked) : anchors B path W ⊆ heads marked := by
  intro u hu
  refine mem_filter.mpr ⟨h hu,?_⟩
  obtain ⟨w,_,rfl⟩ := mem_image.mp hu
  rfl

theorem Pending.target_size (a : Pending B path W) (h : B.Sound X S M)
    (size : T.size = M+S+1) (full : B.P ∪ holes path W = univ) :
    (target B path W X S M).card = width path * W.card := by
  obtain ⟨one,two⟩ := a.left_sizes h size full
  rw [target,List.toFinset_card_of_nodup (a.demand_unique h)]
  simp only [demand,headList,List.length_append,List.length_map,length_toList,one,two,width]
  ring

theorem missing_marks (legal : Legal path M marked.toList) (B : Board T) (W : Finset (Window T))
    (X S : ℕ) (shift : X ≤ S) :
    marked \ target B path W X S M ⊆ (heads marked \ anchors B path W) ∪ B.spent marked := by
  intro z hz
  obtain ⟨m,no⟩ := mem_sdiff.mp hz
  have allow := legal.allowed _ (mem_toList.mpr m)
  rw [mem_target] at no
  cases z with
  | anchor a b =>
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨m,rfl⟩,fun p => no (.inl p)⟩)
  | label x =>
    have inside : x ∈ ranks X S M := by
      rw [ranks,mem_Icc]
      cases path <;> simp [Asset.Allowed] at allow <;> omega
    have old : x ∈ B.labels := by
      by_contra absent
      exact no (.inr (.inl ⟨x,mem_sdiff.mpr ⟨inside,absent⟩,rfl⟩))
    exact mem_union_right _ (mem_inter.mpr ⟨mem_used.mpr (.inl ⟨x,old,rfl⟩),m⟩)
  | length d =>
    have inside : d ∈ bills S M := by
      rw [bills,mem_Icc]
      simp only [Asset.Allowed] at allow
      omega
    have old : d ∈ B.paid := by
      by_contra absent
      exact no (.inr (.inr ⟨d,mem_sdiff.mpr ⟨inside,absent⟩,rfl⟩))
    exact mem_union_right _ (mem_inter.mpr ⟨mem_used.mpr (.inr ⟨d,old,rfl⟩),m⟩)

theorem Pending.edit_size (a : Pending B path W) (h : B.Sound X S M)
    (size : T.size = M+S+1) (full : B.P ∪ holes path W = univ)
    (legal : Legal path M marked.toList) (marks : anchors B path W ⊆ marked)
    (short : (heads marked).card ≤ W.card + e)
    (total : width path * W.card ≤ marked.card + e) :
    (marked \ target B path W X S M).card + (target B path W X S M \ marked).card ≤
      3*e + 2*(B.spent marked).card := by
  have lost := (card_le_card (missing_marks legal B W X S h.1.shift)).trans (card_union_le _ _)
  rw [card_sdiff_of_subset (anchors_heads marks),a.size h] at lost
  have one := card_sdiff_add_card_inter marked (target B path W X S M)
  have eq := card_sdiff_add_card_inter (target B path W X S M) marked
  rw [inter_comm] at one
  rw [a.target_size h size full] at eq
  omega

#print axioms Pending.edit_size

end
end Cut.MixClose
