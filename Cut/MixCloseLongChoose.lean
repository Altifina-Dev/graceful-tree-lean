import Cut.MixCloseLongStep

/-!
Select a window after excluding the marked resources already used.
For a path we choose the window first. For a leaf the successful
request for the low label specifies which parent to use.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree} {B : Board T} {path : Bool} {W : Finset (Window T)} {X S M j : ℕ}
    {marked : Finset Asset} {i : LongCase}

def Success (path : Bool) (M : ℕ) (i : LongCase) (marked : Finset Asset) :=
  wins (longList path M i) (longAsk path M i) marked

theorem long_choice (spend : Finset Asset)
    (room : 2*spend.card < (Success path M i marked).card) :
    ∃ x ∈ longList path M i, ∀ v ∈ longAsk path M i x, v ∈ marked ∧ v ∉ spend := by
  have loss (v : Asset) : Dict.load (Success path M i marked) (longAsk path M i) v ≤ 2 :=
    le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) (long_load ..)
  obtain ⟨x,m,_,d⟩ := Dict.avoid loss spend ∅ (by simpa [Nat.mul_comm] using room)
  obtain ⟨u,t⟩ := mem_filter.mp m
  exact ⟨x,u,fun _ h => ⟨t h,disjoint_left.mp d h⟩⟩

private theorem label_free {x : ℤ} (strip : x < j ∨ (M:ℤ)-j < x)
    (hit : Asset.label x ∈ marked ∧ Asset.label x ∉ blocked B path W M j marked) :
    x ∉ B.labels := by
  intro m
  exact hit.2 (mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr
    ⟨mem_used.mpr (.inl ⟨x,m,rfl⟩),hit.1⟩,strip⟩))

private theorem fee_free {d : ℤ}
    (hit : Asset.length d ∈ marked ∧ Asset.length d ∉ blocked B path W M j marked) :
    d ∉ B.paid := by
  intro m
  exact hit.2 (mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr
    ⟨mem_used.mpr (.inr ⟨d,m,rfl⟩),hit.1⟩,trivial⟩))

private theorem anchor_pending {x : ℤ} (lo : x < j)
    (hit : Asset.anchor x x ∈ marked ∧ Asset.anchor x x ∉ blocked B false W M j marked) :
    ∃ w ∈ W, B.p w.a = x := by
  have m : Asset.anchor x x ∈ anchors B false W := by
    by_contra absent
    exact hit.2 (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hit.1,absent⟩,rfl,lo⟩))
  obtain ⟨w,hw,h⟩ := mem_image.mp m
  exact ⟨w,hw,(Asset.anchor.inj h).1⟩

theorem long_select (h : B.Sound X S M) (a : Pending B path W)
    (legal : Legal path M marked.toList) (marks : anchors B path W ⊆ marked)
    (active : path = true → W.Nonempty) (lo : 20 ≤ j) (hi : j < limit M)
    (room : ∀ i ∈ longCases path M, i.1 = j →
      2*(blocked B path W M j marked).card < (Success path M i marked).card)
    (no : (M:ℤ)-j ∉ B.paid) :
    ∃ w ∈ W, ∃ C, LongStep B C path w X S M j marked := by
  cases path
  · let i : LongCase := (j,0,0)
    have m : i ∈ longCases false M := mem_longCases.mpr ⟨lo,hi,rfl⟩
    obtain ⟨x,hx,use⟩ := long_choice _ (room i m rfl)
    have b := ends_bound m hx
    have low : Asset.anchor x x ∈ longAsk false M i x := mem_insert_self ..
    have high : Asset.label (far M j x) ∈ longAsk false M i x := mem_insert_of_mem
      (mem_singleton_self _)
    obtain ⟨w,hw,xw⟩ := anchor_pending b.strip (use _ low)
    exact ⟨w,hw,long_leaf h (a.waiting _ hw) xw b (label_free (.inr b.high) (use _ high))
      no marked⟩
  · obtain ⟨w,hw⟩ := active rfl
    have ok := legal.allowed _ (mem_toList.mpr (marks (mem_image_of_mem _ hw)))
    let i : LongCase := (j,B.p w.a,B.p w.b)
    have m : i ∈ longCases true M := mem_longCases.mpr ⟨lo,hi,ok⟩
    obtain ⟨x,hx,use⟩ := long_choice _ (room i m rfl)
    have b := ends_bound m hx
    have low := label_free (.inl b.strip) (use _ (mem_insert_self ..))
    have high := label_free (.inr b.high) (use _ (mem_insert_of_mem (mem_insert_self ..)))
    have l := fee_free (use _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self ..))))
    have r := fee_free (use _ (mem_insert_of_mem (mem_insert_of_mem
      (mem_insert_of_mem (mem_singleton_self _)))))
    exact ⟨w,hw,long_path h (a.waiting _ hw) b ok ((mem_longList.mp hx).2.2 rfl)
      low high l r no marked⟩

#print axioms long_select

end
end Cut.MixClose
