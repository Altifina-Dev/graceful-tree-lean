import Cut.MixOpenNeighbors

/-!
Refine the rooted depth order injectively. All earlier neighbors
of a nonroot are equal to its parent. In a path window two
distinct positions cannot have a common outside neighbor, by
closure of the four-vertex interval.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case Edge Layout Scheme Windows)
open scoped Classical
noncomputable section

def serial (T : Tree) (x : T.V) := T.R.depth x*T.size + (Fintype.equivFin T.V x).val

theorem serial_lt {T : Tree} {x y : T.V} (h : T.R.depth x < T.R.depth y) :
    serial T x < serial T y := by
  have sm : (Fintype.equivFin T.V x).val < T.size := (Fintype.equivFin T.V x).isLt
  have cmp := Nat.mul_le_mul_right T.size h
  rw [Nat.succ_mul] at cmp
  unfold serial
  omega

theorem serial_injective (T : Tree) : Function.Injective (serial T) := by
  intro x y e
  rcases lt_trichotomy (T.R.depth x) (T.R.depth y) with l|l|l
  · exact ((serial_lt l).ne e).elim
  · unfold serial at e
    rw [l] at e
    exact (Fintype.equivFin T.V).injective (Fin.ext (Nat.add_left_cancel e))
  exact ((serial_lt l).ne e.symm).elim

namespace Pattern
variable {T : Tree} {F : Board T} {H m : Finset T.V} {f : T.V → T.V}
    {path : Bool} {K w D n l : ℕ} (a : Pattern F H m f path K w D n l)

def rank (x : ↥m) := serial T x.val

theorem prior (x : ↥m) : (Windows.previous a.s (rank (T := T) (m := m)) x).card ≤ 1 := by
  have before (y) (hy : y ∈ Windows.previous a.s (rank (T := T) (m := m)) x) :
      y.val = T.R.parent x.val := by
    obtain ⟨hit,sm⟩ := mem_filter.mp hy
    have e := (a.adjacent x y).mp (mem_filter.mp hit).2
    rw [← T.based.graph] at e
    exact depth_before e (le_of_not_gt (fun h => sm.not_ge (serial_lt h).le))
  apply card_le_one.mpr
  intro y hy z hz
  exact Subtype.ext ((before _ hy).trans (before _ hz).symm)

theorem distinct (on : path = true) (i j k) (y : ↥m)
    (out : ¬ a.win.Inside y) (p : MixWeight.nextTo a.s (a.win.slot i j) y)
    (q : MixWeight.nextTo a.s (a.win.slot i k) y) : j = k := by
  subst path
  let v (z : Pos true) := a.u i z
  let p0 : Pos true := ⟨0,by decide⟩
  let p1 : Pos true := ⟨1,by decide⟩
  let p2 : Pos true := ⟨2,by decide⟩
  let p3 : Pos true := ⟨3,by decide⟩
  let Z := ({v p3,v p2,v p1,v p0} : Finset T.V)
  have old : Whole T {v p0} := by simp [Whole]
  have next (z t : Pos true) (step : z.val+1 = t.val) : T.G.Adj (v t) (v z) :=
    (a.temp.chain i t i z).mpr ⟨rfl,.inr step⟩
  have two := old.step (mem_singleton_self _) (next p0 p1 rfl)
  have three := two.step (mem_insert_self _ _) (next p1 p2 rfl)
  have all : Whole T Z := three.step (mem_insert_self _ _) (next p2 p3 rfl)
  have ns : y.val ∉ Z := by
    intro m
    apply out
    simp only [Z,mem_insert,mem_singleton] at m
    rcases m with e|e|e|e
    · exact ⟨i,p3,Subtype.ext e.symm⟩
    · exact ⟨i,p2,Subtype.ext e.symm⟩
    · exact ⟨i,p1,Subtype.ext e.symm⟩
    exact ⟨i,p0,Subtype.ext e.symm⟩
  have hit (t : Pos true) (edge : MixWeight.nextTo a.s (a.win.slot i t) y) :
      v t ∈ near T.R Z y.val := by
    refine mem_near.mpr ⟨?_,?_⟩
    · have cover : ∀ t : Pos true, t = p3 ∨ t = p2 ∨ t = p1 ∨ t = p0 := by
        unfold p3 p2 p1 p0
        decide
      rcases cover t with rfl|rfl|rfl|rfl <;> simp [Z]
    rw [T.based.graph]
    exact ((a.adjacent _ _).mp edge).symm
  have cmp := card_le_one.mp (all.closed y.val ns) _ (hit j p) _ (hit k q)
  exact (a.temp.inj cmp).2

end Pattern

#print axioms Pattern.prior
#print axioms Pattern.distinct

end
end Cut.MixOpen
