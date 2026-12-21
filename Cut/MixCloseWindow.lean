import Cut.MixCloseRepresent

/-!
Project the indexed positions of a window to tree vertices.
The only inactive positions are the single leaf or the two
internal vertices of the indicated path.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open MixWeight (Edge retained)
open scoped Classical
noncomputable section

variable {T : Tree} {J C W : Type*} [Fintype W] {path zero : Bool} {mobile : Finset T.V}
  {P : MixWeight.Plan ↥mobile J C W path} {t : Picks P} {F : Board T}
  {X S M : ℕ} {marked : Finset Asset} {x y : ↥mobile} {g : Edge ↥mobile} {v : T.V}

open MixWeight (Pos)
variable {w : W}

def second (p : Bool) : Pos p := ⟨1,by cases p <;> decide⟩
def third (p : Bool) : Pos p := ⟨if p then 2 else 1,by cases p <;> decide⟩
def last (p : Bool) : Pos p := ⟨if p then 3 else 0,by cases p <;> decide⟩

def window (P : MixWeight.Plan ↥mobile J C W path) (w : W) : Window T :=
  ⟨(P.first w).val,(P.U.slot w (second path)).val,
    (P.U.slot w (third path)).val,(P.U.slot w (last path)).val⟩

def Picks.waiting (t : Picks P) := (univ.filter t.Wait).image (window P)

theorem mem_waiting {u : Window T} : u ∈ t.waiting ↔ ∃ w, t.Wait w ∧ window P w = u := by
  simp [Picks.waiting]

theorem window_inj (P : MixWeight.Plan ↥mobile J C W path) : Function.Injective (window P) :=
  fun _ _ e => P.first_inj (Subtype.ext (congrArg Window.a e))

theorem inside_iff :
    v ∈ (window P w).inside path ↔ ∃ i, ¬retained i ∧ (P.U.slot w i).val = v := by
  have eq (i : Pos path) : ¬retained i ↔ i = second path ∨ (path = true ∧ i = third path) := by
    unfold retained
    revert i
    cases path <;> decide
  simp_rw [eq]
  cases path <;> simp [window,Window.inside,or_and_right,exists_or,eq_comm]

theorem Picks.live_slot (h : t.Wait w) (i : Pos path) :
    t.Live (P.U.slot w i) ↔ retained i := by
  have same : P.L.comp (P.U.slot w i) = P.L.comp (P.first w) := P.U.same _ _
  rw [Picks.Live,same,P.U.live_slot]
  exact ⟨fun a => a.2 h.2,fun a => ⟨h.1,fun _ => a⟩⟩

theorem Model.adjacent (m : Model F mobile P M) (w : W) (i : Pos path)
    (no : ¬retained i) (v : T.V) :
    T.G.Adj (P.U.slot w i).val v ↔ ∃ j : Pos path,
      (i.val+1 = j.val ∨ j.val+1 = i.val) ∧ (P.U.slot w j).val = v := by
  constructor
  · intro e
    have link := P.neighbor_link ((m.edge _ ⟨v,m.inside w i no v e⟩).mp e)
    obtain ⟨j,h,g⟩ := link.resolve_right (fun k => no k.1)
    exact ⟨j,h,congrArg Subtype.val g⟩
  rintro ⟨j,a|b,rfl⟩
  · exact (m.edge _ _).mpr (P.shape.consecutive w i j a.symm)
  exact (m.edge _ _).mpr (MixWeight.nextTo_swap (P.shape.consecutive w j i b.symm))

theorem Model.first_neighbors (m : Model F mobile P M) (w : W) (v : T.V) :
    T.G.Adj (window P w).x v ↔ v = (window P w).a ∨ (path = true ∧ v = (window P w).y) := by
  have no : ¬retained (second path) := by unfold retained; cases path <;> decide
  have index (j : Pos path) : (second path).val+1 = j.val ∨ j.val+1 = (second path).val ↔
      j = MixWeight.Reserve.first path ∨ path = true ∧ j = third path := by
    revert j
    cases path <;> decide
  rw [window,m.adjacent w _ no]
  simp_rw [index]
  simp [MixWeight.Plan.first,or_and_right,exists_or,eq_comm]

theorem Model.last_neighbors (m : Model F mobile P M) (w : W) (hp : path = true) (v : T.V) :
    T.G.Adj (window P w).y v ↔ v = (window P w).x ∨ v = (window P w).b := by
  subst path
  have no : ¬retained (third true) := by unfold retained; decide
  have index (j : Pos true) : (third true).val+1 = j.val ∨ j.val+1 = (third true).val ↔
      j = second true ∨ j = last true := by revert j; decide
  rw [window,m.adjacent w _ no]
  simp_rw [index]
  simp [or_and_right,exists_or,eq_comm]

#print axioms Model.first_neighbors
#print axioms Model.last_neighbors

end
end Cut.MixClose
