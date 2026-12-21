import Cut.MixCloseLinks

/-!
Every new board edge is represented by a paid regular edge.
This converse is needed both for injectivity and for showing
that no new payment spends a marked length.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open MixWeight (Edge retained)
open scoped Classical
noncomputable section

variable {T : Tree} {J C W : Type*} [Fintype W] {path zero : Bool} {mobile : Finset T.V}
  {P : MixWeight.Plan ↥mobile J C W path} {t : Picks P} {F : Board T}
  {X S M : ℕ} {marked : Finset Asset} {x y : ↥mobile} {g : Edge ↥mobile} {v : T.V}

namespace Model
variable (m : Model F mobile P M) (h : F.Sound X S M)
include m h

theorem origin (hv : v ∈ arcs T.R (t.board F).P) :
    v ∈ arcs T.R F.P ∨ ∃ e, t.Paid e ∧ F.arc e = v := by
  obtain ⟨left,ne,right⟩ := mem_arcs.mp hv
  have adj : T.G.Adj v (T.R.parent v) := by rw [← T.based.graph]; exact T.R.adj_parent ne
  have one : child T.R v (T.R.parent v) = v := if_pos rfl
  have two : child T.R (T.R.parent v) v = v := by
    refine if_neg fun e => ?_
    have t := T.R.fall _ (T.R.ne_root adj.ne.symm e)
    rw [e] at t
    exact t.not_ge (T.R.fall _ ne).le
  rcases mem_board.mp left with a|⟨x,hx,xe⟩ <;> rcases mem_board.mp right with b|⟨y,hy,ye⟩
  · exact .inl (mem_arcs.mpr ⟨a,ne,b⟩)
  · have g := (m.touch y (F.p v)).mpr ⟨_,a,by rw [ye]; exact adj.symm,rfl⟩
    exact .inr ⟨_,(Picks.contact g).mpr hy,by rw [Board.arc,h.locate a,ye]; exact two⟩
  · have g := (m.touch x (F.p (T.R.parent v))).mpr ⟨_,b,by rwa [xe],rfl⟩
    exact .inr ⟨_,(Picks.contact g).mpr hx,by rw [Board.arc,h.locate b,xe]; exact one⟩
  rcases (m.edge x y).mp (by rwa [xe,ye]) with g|g
  · exact .inr ⟨_,(Picks.mobile g).mpr ⟨hx,hy⟩,by rw [Board.arc,xe,ye]; exact one⟩
  exact .inr ⟨_,(Picks.mobile g).mpr ⟨hy,hx⟩,by rw [Board.arc,xe,ye]; exact two⟩

variable (a : t.Valid M zero marked)
include a

theorem length_inj : Set.InjOn (fee T (t.board F).p) (arcs T.R (t.board F).P) := by
  intro u hu v hv e
  have old := m.extends_board t
  rcases m.origin h hu with left|⟨x,hx,rfl⟩ <;> rcases m.origin h hv with right|⟨y,hy,rfl⟩
  · rw [old_fee old.2 left,old_fee old.2 right] at e
    exact h.1.lengths left right e
  · rw [old_fee old.2 left,(m.realize h a hy).2] at e
    exact (m.avoid_fee a hy (mem_image.mpr ⟨_,left,e⟩)).elim
  · rw [(m.realize h a hx).2,old_fee old.2 right] at e
    exact (m.avoid_fee a hx (mem_image.mpr ⟨_,right,e.symm⟩)).elim
  rw [(m.realize h a hx).2,(m.realize h a hy).2] at e
  exact congrArg F.arc (a.distinct hx hy e)

theorem clean : Clean F (t.board F) marked := by
  refine ⟨m.extends_board t,fun _ hv => unmarked_label a hv,?_⟩
  intro v hv hit
  rcases m.origin h hv with old|⟨g,hg,rfl⟩
  · exact old
  rw [(m.realize h a hg).2] at hit
  exact ((a.payment hg).2.2.2 hit).elim

theorem sound : (t.board F).Sound X S M := by
  have old := m.extends_board t
  exact ⟨⟨empty_subset _,h.1.shift,m.board_inj a h,m.length_inj h a,
    fun _ v => m.board_range a h v,fun i l u => old.labels (h.1.lower i l u),
    fun i l u => old.labels (h.1.upper i l u),fun i l u => old.paid (h.1.covers i l u)⟩,
    old.labels h.2⟩

end Model

#print axioms Model.clean
#print axioms Model.sound

end
end Cut.MixClose
