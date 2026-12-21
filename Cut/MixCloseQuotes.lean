import Cut.MixClosePicks

/-!
Recover all requested values. Every omitted length request at
zero is attached to a leaf window, since a path end has no site
contact. Every held live label is one of its anchor's two values.
-/

namespace Cut.MixClose.Picks
open MixRepair Finset
open MixWeight (Result Edge retained)
open scoped Classical
noncomputable section

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path zero : Bool}
    {P : MixWeight.Plan V J C W path} {t : Picks P} {M : ℕ} {marked : Finset Asset}
    {x y : V} {g f : Edge V} {w : W}

theorem Valid.anchor (a : t.Valid M zero marked) (h : t.Wait w) :
    MixMark.head path M (t.label (P.first w)) ∈ marked := by
  have m : MixMark.head path M (t.label (P.first w)) ∈ t.asks M zero (P.L.comp (P.first w)) :=
    (MixPlace.mem_anchor P).mpr ⟨w,P.mem_windows.mpr rfl,h.2,rfl⟩
  exact a.admit _ h.1 _ m

theorem Valid.end_value (a : t.Valid M zero marked) (h : t.Wait w)
    (i : MixWeight.Pos path) (r : retained i) :
    t.label (P.U.slot w i) = if i.val = 0 then t.label (P.first w)
      else t.label (P.first w) + gap M := by
  obtain ⟨u,hu,vals⟩ := (a.legal _ h.1).anchor w h.2
  have same : P.L.comp (P.U.slot w i) = P.L.comp (P.first w) := P.U.same _ _
  rw [label,label,same,vals i r,← P.D.endAt_eq P.K.valid r hu,a.range]
  have first : (t.data (P.L.comp (P.first w))).label (P.first w) = u.a :=
    vals _ (Or.inl rfl)
  rw [first,MixWeight.Reserve.endAt,add_sub_cancel_right]

theorem Valid.at_end (a : t.Valid M zero marked) (h : t.Wait w)
    (i : MixWeight.Pos path) (r : retained i) :
    t.label (P.U.slot w i) = t.label (P.first w) ∨
      path = true ∧ t.label (P.U.slot w i) = t.label (P.first w) + gap M := by
  rw [a.end_value h i r]
  split
  · exact .inl rfl
  next b => exact .inr ⟨(r.resolve_left b).1,rfl⟩

theorem Valid.vertices (a : t.Valid M zero marked) (h : t.Live x) :
    Covers path M zero marked (t.asks M zero (P.L.comp x)) (.inl (t.label x)) := by
  by_cases held : P.U.Held (t.data (P.L.comp x)).pending x
  · obtain ⟨w,i,rfl,yes⟩ := held
    have same : P.L.comp (P.U.slot w i) = P.L.comp (P.first w) := P.U.same _ _
    have live := h.2 w i rfl yes
    have wait : t.Wait w := by rw [Wait,← same]; exact ⟨h.1,yes⟩
    refine (a.admit _ h.1).anchor ?_ (a.at_end wait i live)
    rw [same]
    exact (MixPlace.mem_anchor P).mpr ⟨w,P.mem_windows.mpr rfl,wait.2,rfl⟩
  exact .inl ((MixPlace.mem_label P).mpr ⟨x,P.mem_block.mpr rfl,held,rfl⟩)

theorem Valid.edges (a : t.Valid M zero marked) (h : t.Paid g) :
    Covers path M zero marked (t.asks M zero (P.L.comp g.left))
      (.inr (g.read (t.data (P.L.comp g.left)).label)) := by
  by_cases no : zero = true ∧ ∃ w, g = P.zeroEdge w ∧
      (t.data (P.L.comp g.left)).pending w = true
  · obtain ⟨rfl,w,rfl,pending⟩ := no
    have leaf : path = false := by
      by_contra! p
      have m : (0:ℤ) ∈ MixWeight.contactsAt P.s (P.first w) :=
        MixWeight.mem_contactsAt.mpr h.1
      rw [MixWeight.Plan.first,P.order.free w _ (.inl (Bool.eq_true_of_not_eq_false p))] at m
      contradiction
    subst path
    rw [MixWeight.Plan.zeroEdge,MixWeight.Edge.read,sub_zero]
    exact (a.admit _ h.2.1).contact
      ((MixPlace.mem_anchor P).mpr ⟨w,P.mem_windows.mpr rfl,pending,rfl⟩)
  exact .inl ((MixPlace.mem_fee P).mpr ⟨g,P.mem_arcs.mpr ⟨h.1,rfl⟩,⟨h.2.2,rfl⟩,no⟩)

#print axioms Valid.vertices
#print axioms Valid.edges

end
end Cut.MixClose.Picks
