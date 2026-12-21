import Cut.MixClose

/-!
Numerical entries added by selection avoid all marks for labels
and lengths. Only hits from the original opening can therefore
reduce the supply of those marks.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree}

structure Clean (F B : Board T) (marked : Finset Asset) : Prop where
  old : B.Extends F
  labels : ∀ x ∈ B.P, Asset.label (B.p x) ∈ marked → x ∈ F.P
  fees : ∀ x ∈ arcs T.R B.P, Asset.length (fee T B.p x) ∈ marked → x ∈ arcs T.R F.P

variable {F B : Board T} {A : ℕ → Finset T.V} {z : ℕ → T.V → ℤ}
    {path : Bool} {M S G b L : ℕ} {marked : Finset Asset}

theorem Clean.opening (c : Clean F B marked) (menu : Menu T F.P F.p M S L A z)
    (same : ∀ j ≤ S/10, ∀ v ∈ A j, ∀ x ∈ B.P, T.G.Adj v x → x ∈ F.P) :
    Opening B M S A z marked := MixClose.opening menu c.old c.labels same

theorem Clean.spent (c : Clean F B marked) (legal : Legal path M marked.toList) {u : Asset}
    (hu : u ∈ B.spent marked) :
    (∃ x ∈ fixed T F.P F.p M, Asset.label x = u) ∨ ∃ d ∈ charges T F.P F.p M, Asset.length d = u := by
  obtain ⟨hit,m⟩ := mem_inter.mp hu
  have ok := legal.allowed _ (mem_toList.mpr m)
  rcases mem_used.mp hit with ⟨x,hx,rfl⟩|⟨d,hd,rfl⟩
  · obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have old := c.labels v hv m
    refine .inl ⟨_,mem_filter.mpr ⟨mem_image.mpr ⟨_,old,(c.old.2 old).symm⟩,?_⟩,rfl⟩
    cases path <;> simp only [Asset.Allowed] at ok <;> omega
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
  have old := c.fees v hv m
  refine .inr ⟨_,mem_filter.mpr ⟨mem_image.mpr ⟨_,old,(old_fee c.old.2 old).symm⟩,?_⟩,rfl⟩
  simp only [Asset.Allowed] at ok
  omega

theorem Clean.total (c : Clean F B marked) (legal : Legal path M marked.toList)
    (s : Sparse T F.P F.p M G b) :
    (B.spent marked).card ≤ (fixed T F.P F.p M).card + b := by
  let labels := (fixed T F.P F.p M).image Asset.label
  let fees := (charges T F.P F.p M).image Asset.length
  have sub : B.spent marked ⊆ labels ∪ fees := by
    intro u hu
    exact mem_union.mpr ((c.spent legal hu).imp mem_image.mpr mem_image.mpr)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (card_image_le.trans s.bills)))

theorem Clean.strips (c : Clean F B marked) (legal : Legal path M marked.toList)
    (s : Sparse T F.P F.p M G b) (j : ℕ) :
    (B.endSpent M j marked).card ≤ 3*b + 32*(j/G+1) := by
  let low := ((fixed T F.P F.p M).filter (fun x => x < (j:ℤ))).image Asset.label
  let high := ((fixed T F.P F.p M).filter (fun x => (M:ℤ)-j < x)).image Asset.label
  let fees := (charges T F.P F.p M).image Asset.length
  have sub : B.endSpent M j marked ⊆ low ∪ high ∪ fees := by
    intro u hu
    obtain ⟨hit,strip⟩ := mem_filter.mp hu
    rcases c.spent legal hit with ⟨x,hx,rfl⟩|⟨d,hd,rfl⟩
    · apply mem_union_left
      rcases strip with lo|hi
      · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,lo⟩))
      exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,hi⟩))
    exact mem_union_right _ (mem_image_of_mem _ hd)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ((Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (s.low j))
      (card_image_le.trans (s.high j)))) (card_image_le.trans s.bills)).trans ?_))
  omega

#print axioms Clean.total
#print axioms Clean.strips

end
end Cut.MixClose
