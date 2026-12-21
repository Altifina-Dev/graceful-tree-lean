import Cut.MixCloseBoard

/-!
Send each regular edge to its physical child endpoint. For a
site contact, locate the site by its fixed label. The recovered
length equals the numerical reading, without any further choice
of sign.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open MixWeight (Edge retained)
open scoped Classical
noncomputable section

variable {T : Tree} {J C W : Type*} [Fintype W] {path zero : Bool} {mobile : Finset T.V}
  {P : MixWeight.Plan ↥mobile J C W path} {t : Picks P} {F : Board T}
  {X S M : ℕ} {marked : Finset Asset} {x y : ↥mobile} {g : Edge ↥mobile} {v : T.V}

def Board.locate (F : Board T) (z : ℤ) :=
  if h : ∃ v ∈ F.P, F.p v = z then h.choose else T.R.root

def Board.arc (F : Board T) {mobile : Finset T.V} : Edge ↥mobile → T.V
  | .mobile x y => child T.R x.val y.val
  | .contact x b => child T.R x.val (F.locate b)

theorem Board.Sound.locate (h : F.Sound X S M) (m : v ∈ F.P) :
    F.locate (F.p v) = v := by
  have yes : ∃ u ∈ F.P, F.p u = F.p v := ⟨_,m,rfl⟩
  rw [Board.locate,dif_pos yes]
  exact h.1.labels yes.choose_spec.1 m yes.choose_spec.2

theorem child_mem {B : Board T} {u : T.V} (hu : u ∈ B.P) (hv : v ∈ B.P) (e : T.G.Adj u v) :
    child T.R u v ∈ arcs T.R B.P ∧ fee T B.p (child T.R u v) = |B.p u-B.p v| := by
  rw [← T.based.graph] at e
  refine ⟨?_,fee_child e⟩
  rcases child_choice e with ⟨a,b⟩|⟨a,b⟩
  · rw [a,mem_arcs,b]
    exact ⟨hu,T.R.ne_root e.ne b,hv⟩
  rw [a,mem_arcs,b]
  exact ⟨hv,T.R.ne_root e.ne.symm b,hu⟩

namespace Model
variable (m : Model F mobile P M) (h : F.Sound X S M)
include m h

theorem realize (a : t.Valid M zero marked) (hg : t.Paid g) :
    F.arc g ∈ arcs T.R (t.board F).P ∧
      fee T (t.board F).p (F.arc g) = g.read t.label := by
  cases g with
  | mobile x y =>
    obtain ⟨u,v⟩ := (Picks.mobile hg.1).mp hg
    have e := (m.edge x y).mpr (.inl hg.1)
    have mem := child_mem (Picks.placed u F) (Picks.placed v F) e
    rw [Picks.value,Picks.value,abs_sub_comm] at mem
    exact mem
  | contact x b =>
    obtain ⟨y,hy,e,rfl⟩ := (m.touch x b).mp hg.1
    have u := (Picks.contact hg.1).mp hg
    have old := m.extends_board t
    have mem := child_mem (Picks.placed u F) (old.1 hy) e
    have low : 1 ≤ t.label x - F.p y := (a.payment hg).1
    rw [Picks.value,old.2 hy,abs_of_nonneg (by omega)] at mem
    rw [Board.arc,h.locate hy]
    exact mem

theorem charged (a : t.Valid M zero marked) (hg : t.Paid g) :
    g.read t.label ∈ (t.board F).paid := mem_image.mpr ⟨_,m.realize h a hg⟩

end Model

#print axioms Model.realize

end
end Cut.MixClose
