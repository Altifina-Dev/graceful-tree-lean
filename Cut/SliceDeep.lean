import Cut.SliceBlocks

namespace Cut.Slice

open G57 Finset
open scoped Classical

variable {V : Type*} {R : Rooting V} {F : Finset V} {x : V} {L : ℕ}

theorem Below.root (R : Rooting V) (x : V) : Below R R.root x := by
  induction x using WellFounded.induction (measure R.depth).wf with
  | h x ih =>
    by_cases e : x = R.root
    · rw [e]
      exact .self
    exact .step e (ih _ (R.fall x e))

theorem deepest (closed : Stable R F) (big : L < F.card) :
    ∃ x ∈ F, L < (branch R F x).card ∧
      ∀ y ∈ F, R.depth x < R.depth y → (branch R F y).card ≤ L := by
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < F.card)
  have e : branch R F R.root = F := by
    ext z
    simp [mem_branch,Below.root]
  let S := F.filter fun v => L < (branch R F v).card
  have n : S.Nonempty :=
    ⟨R.root,mem_filter.mpr ⟨closed.up (Below.root R v) hv,by rw [e]; exact big⟩⟩
  obtain ⟨x,hx,maximal⟩ := exists_max_image S R.depth n
  obtain ⟨m,a⟩ := mem_filter.mp hx
  refine ⟨x,m,a,?_⟩
  intro y hy d
  by_contra! h
  exact d.not_ge (maximal y (mem_filter.mpr ⟨hy,h⟩))

theorem children (closed : Stable R F)
    (small : ∀ y ∈ F, R.depth x < R.depth y → (branch R F y).card ≤ L) :
    ∃ h, Blocks R ((branch R F x).erase x) L h := by
  let B := (branch R F x).erase x
  letI : Nonempty V := ⟨x⟩
  have give (v) (hv : v ∈ B) :
      ∃ c, R.parent c = x ∧ c ≠ R.root ∧ Below R c v := by
    obtain ⟨ne,h⟩ := mem_erase.mp hv
    exact (mem_branch.mp h).2.child ne
  choose! f hf nf lf using give
  have inside (v) (hv : v ∈ B) : f v ∈ F :=
    closed.up (lf v hv) (mem_branch.mp (mem_erase.mp hv).2).1
  have grow (v) (hv : v ∈ B) : R.depth x < R.depth (f v) := by
    simpa only [hf v hv] using R.fall _ (nf v hv)
  refine ⟨f,?_,?_,?_⟩
  · intro v hv
    have ne : f v ≠ x := fun e => (grow v hv).ne (congrArg R.depth e.symm)
    exact mem_erase.mpr ⟨ne,mem_branch.mpr ⟨inside v hv,
      .step (nf v hv) (by rw [hf v hv]; exact .self)⟩⟩
  · intro z
    by_cases h : (batch B f z).Nonempty
    · obtain ⟨v,hv⟩ := h
      obtain ⟨p,rfl⟩ := mem_filter.mp hv
      apply le_trans _ (small _ (inside _ p) (grow v p))
      apply card_le_card
      intro y hy
      obtain ⟨m,e⟩ := mem_filter.mp hy
      exact mem_branch.mpr ⟨(mem_branch.mp (mem_erase.mp m).2).1,e ▸ lf y m⟩
    change (batch B f z).card ≤ L
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega
  intro v hv hp
  have ne : v ≠ f v := fun e =>
    (mem_erase.mp hp).1 ((congrArg R.parent e).trans (hf v hv))
  exact (lf _ hp).same_parent ((lf _ hv).up ne) ((hf _ hp).trans (hf _ hv).symm)
    (nf _ hp) (nf _ hv)

end Cut.Slice
