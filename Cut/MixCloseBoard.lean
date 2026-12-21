import Cut.MixClosePay

/-!
Insert the live vertices of the chosen components in one step.
The fixed-label screen and the numerical consistency theorem
give injectivity within and across the two vertex sets.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open MixWeight (Edge retained)
open scoped Classical
noncomputable section

variable {T : Tree} {J C W : Type*} [Fintype W] {path zero : Bool} {mobile : Finset T.V}
  {P : MixWeight.Plan ↥mobile J C W path} {t : Picks P} {F : Board T}
  {X S M : ℕ} {marked : Finset Asset} {x y : ↥mobile} {g : Edge ↥mobile} {v : T.V}

def Picks.board (t : Picks P) (F : Board T) : Board T :=
  ⟨F.P ∪ (univ.filter t.Live).image Subtype.val,
    fun v => if h : v ∈ mobile then t.label ⟨v,h⟩ else F.p v⟩

theorem mem_board : v ∈ (t.board F).P ↔ v ∈ F.P ∨ ∃ x : ↥mobile, t.Live x ∧ x.val = v := by
  simp [Picks.board]

theorem Picks.placed (h : t.Live x) (F : Board T) : x.val ∈ (t.board F).P :=
  mem_board.mpr (.inr ⟨x,h,rfl⟩)

theorem Picks.value (t : Picks P) (F : Board T) (x : ↥mobile) :
    (t.board F).p x.val = t.label x := by simp [board]

namespace Model
variable (m : Model F mobile P M)
include m

theorem extends_board (t : Picks P) : (t.board F).Extends F := by
  refine ⟨subset_union_left,fun v hv => ?_⟩
  exact dif_neg (disjoint_right.mp m.away hv)

theorem live : x.val ∈ (t.board F).P ↔ t.Live x := by
  refine ⟨fun h => ?_,fun h => Picks.placed h _⟩
  obtain ⟨y,g,e⟩ := (mem_board.mp h).resolve_left (disjoint_left.mp m.away x.property)
  exact Subtype.ext e ▸ g

variable (a : t.Valid M zero marked) (h : F.Sound X S M)
include a

theorem avoid_label (hx : t.Live x) : t.label x ∉ F.labels := by
  obtain ⟨lo,hi,no,_⟩ := a.vertex hx
  exact fun v => no (m.fixed (mem_filter.mpr ⟨v,lo,hi⟩))

theorem avoid_fee (hg : t.Paid g) : g.read t.label ∉ F.paid := by
  obtain ⟨lo,hi,no,_⟩ := a.payment hg
  exact fun v => no (m.charges (mem_filter.mpr ⟨v,lo,hi⟩))

omit m in
theorem unmarked_label (hv : v ∈ (t.board F).P)
    (mark : Asset.label ((t.board F).p v) ∈ marked) : v ∈ F.P := by
  rcases mem_board.mp hv with u|⟨x,hx,rfl⟩
  · exact u
  rw [Picks.value] at mark
  exact ((a.vertex hx).2.2.2 mark).elim

include h

theorem board_range (hv : v ∈ (t.board F).P) :
    -(X:ℤ) ≤ (t.board F).p v ∧ (t.board F).p v ≤ (M:ℤ)+S-X := by
  rcases mem_board.mp hv with u|⟨x,hx,rfl⟩
  · rw [(m.extends_board t).2 u]
    exact h.1.range _ u
  rw [Picks.value]
  obtain ⟨lo,hi,_⟩ := a.vertex hx
  have := h.1.shift
  omega

theorem board_inj : Set.InjOn (t.board F).p (t.board F).P := by
  intro u hu v hv e
  have old := m.extends_board t
  rcases mem_board.mp hu with left|⟨x,hx,rfl⟩ <;> rcases mem_board.mp hv with right|⟨y,hy,rfl⟩
  · rw [old.2 left,old.2 right] at e
    exact h.1.labels left right e
  · rw [old.2 left,Picks.value] at e
    exact (m.avoid_label a hy (mem_image.mpr ⟨_,left,e⟩)).elim
  · rw [Picks.value,old.2 right] at e
    exact (m.avoid_label a hx (mem_image.mpr ⟨_,right,e.symm⟩)).elim
  rw [Picks.value,Picks.value] at e
  exact congrArg Subtype.val (a.injective hx hy e)

end Model

#print axioms Model.board_inj

end
end Cut.MixClose
