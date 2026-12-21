import Cut.MixCloseWindow

/-!
The live board and the window interiors partition the selected
part of the tree. Each image window has the anchor that its
component requested from the mark list.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open MixWeight (Edge retained)
open scoped Classical
noncomputable section

variable {T : Tree} {J C W : Type*} [Fintype W] {path zero : Bool} {mobile : Finset T.V}
  {P : MixWeight.Plan ↥mobile J C W path} {t : Picks P} {F : Board T}
  {X S M : ℕ} {marked : Finset Asset} {x y : ↥mobile} {g : Edge ↥mobile} {v : T.V}

variable {w : W}

theorem Model.waiting (m : Model F mobile P M) (h : t.Wait w) :
    Waiting (t.board F) path (window P w) := by
  refine ⟨?_,?_,?_,m.first_neighbors w,m.last_neighbors w⟩
  · exact Picks.placed ⟨h.1,P.first_live _ _⟩ F
  · intro p
    have r : retained (last path) := by unfold retained; cases path <;> decide
    refine ⟨Picks.placed ((Picks.live_slot h _).mpr r) F,?_⟩
    intro e
    have eq : P.U.slot w (MixWeight.Reserve.first path) = P.U.slot w (last path) :=
      Subtype.ext e
    have index := congrArg Fin.val (P.U.inj eq).2
    simp [MixWeight.Reserve.first,last,p] at index
  refine disjoint_left.mpr ?_
  intro v hv b
  obtain ⟨i,no,rfl⟩ := inside_iff.mp hv
  exact no ((Picks.live_slot h i).mp (m.live.mp b))

theorem Model.pending (m : Model F mobile P M) (t : Picks P) :
    Pending (t.board F) path t.waiting := by
  constructor
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_waiting.mp hv
    exact m.waiting hw
  · intro u hu v hv ne
    obtain ⟨i,_,rfl⟩ := mem_waiting.mp hu
    obtain ⟨j,_,rfl⟩ := mem_waiting.mp hv
    refine disjoint_left.mpr ?_
    intro z hz h
    obtain ⟨a,_,rfl⟩ := inside_iff.mp hz
    obtain ⟨b,_,e⟩ := inside_iff.mp h
    exact ne (congrArg (window P) (P.U.inj (Subtype.ext e)).1.symm)
  intro u hu v hv eq
  obtain ⟨i,_,rfl⟩ := mem_waiting.mp hu
  obtain ⟨j,_,rfl⟩ := mem_waiting.mp hv
  exact congrArg (window P) (P.first_inj (Subtype.ext eq))

theorem Picks.Valid.marks (a : t.Valid M zero marked) (F : Board T) :
    anchors (t.board F) path t.waiting ⊆ marked := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  obtain ⟨w,h,rfl⟩ := mem_waiting.mp hv
  have r : retained (last path) := by unfold retained; cases path <;> decide
  have hit := a.anchor h
  simp only [Window.anchor,window,Picks.value,a.end_value h _ r]
  cases path <;> simpa [MixMark.head,last] using hit

theorem mem_selected :
    v ∈ selected P t.kept ↔ ∃ x : ↥mobile, P.L.comp x ∈ t.kept ∧ x.val = v := by
  simp [selected]

theorem Picks.cover (t : Picks P) (F : Board T) :
    (t.board F).P ∪ holes path t.waiting = F.P ∪ selected P t.kept := by
  ext v
  rw [mem_union,mem_union,mem_board,mem_selected]
  constructor
  · rintro ((old|⟨x,h,rfl⟩)|inside)
    · exact .inl old
    · exact .inr ⟨x,h.1,rfl⟩
    obtain ⟨u,hu,h⟩ := mem_holes.mp inside
    obtain ⟨w,hw,rfl⟩ := mem_waiting.mp hu
    obtain ⟨i,_,rfl⟩ := inside_iff.mp h
    exact .inr ⟨_,by rw [P.U.same]; exact hw.1,rfl⟩
  rintro (old|⟨x,h,rfl⟩)
  · exact .inl (.inl old)
  by_cases live : t.Live x
  · exact .inl (.inr ⟨_,live,rfl⟩)
  have no : ¬P.U.Live (t.data (P.L.comp x)).pending x := fun a => live ⟨h,a⟩
  unfold MixWeight.Windows.Live at no
  push Not at no
  obtain ⟨w,i,rfl,yes,bad⟩ := no
  rw [P.U.same] at yes h
  exact .inr (mem_holes.mpr ⟨_,mem_waiting.mpr ⟨w,⟨h,yes⟩,rfl⟩,
    inside_iff.mpr ⟨i,bad,rfl⟩⟩)

#print axioms Model.pending
#print axioms Picks.Valid.marks
#print axioms Picks.cover

end
end Cut.MixClose
