import Cut.MixOpenCellEdges
import Cut.MixOpenTight

/-!
Separate the geometry of the degree-two runs from the scheduled
leaf supply. The two sides of each scheduled run then inherit
the actual adjacency relation of the original tree.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

structure Host (T : Tree) (H C : Finset T.V) (p : T.V → ℤ)
    (L S D : ℕ) (u f : ℕ → ℕ) (r : ℕ → T.V) (w : ℕ → ℕ → T.V) : Prop
    extends Market T H C p L 2 S D u f r where
  placed : H ⊆ fence T
  leaves : C ⊆ T.leaf
  runs : Fragments T (extent L S) 18 w

variable {T : Tree} {H C : Finset T.V} {p : T.V → ℤ}
    {L S D : ℕ} {u f : ℕ → ℕ} {r : ℕ → T.V} {w : ℕ → ℕ → T.V}

theorem leaf_adj {v x : T.V} (h : x ∈ T.leaf) :
    T.G.Adj x v ↔ T.R.parent x = v := by
  have no (y : T.V) : T.R.parent y ≠ x := fun e =>
    T.mem_core.mp (e ▸ T.parent_core) (T.mem_leaf.mp h)
  rw [T.neighbors]
  exact ⟨fun e => e.2.resolve_right (no v),fun e =>
    ⟨fun t => no x (e.trans t.symm),.inl e⟩⟩

namespace Host
variable (s : Host T H C p L S D u f r w)
include s

theorem outer : Disjoint H C := disjoint_left.mpr fun _ h m =>
  T.mem_core.mp (fence_core (s.placed h)) (T.mem_leaf.mp (s.leaves m))

theorem ordinary_mem {y : ℕ} (h : y ∈ ordinary L 2 S) :
    r (y-4) ∈ C := (s.scheduled (mem_sdiff.mp h).1).1

theorem apart {i j : ℕ} (a : i ≤ extent L S) (b : j < 18) : w i j ∉ H ∪ C := by
  intro m
  obtain ⟨lane,no⟩ := mem_sdiff.mp (s.runs.free _ a _ b)
  rcases mem_union.mp m with h|h
  · exact no (s.placed h)
  exact T.mem_core.mp (mem_sdiff.mp lane).1 (T.mem_leaf.mp (s.leaves h))

theorem isolated {i j : ℕ} (a : i ≤ extent L S) (b : 0 < j) (c : j+1 < 18)
    {x : T.V} (hx : x ∈ H ∪ C) : ¬ T.G.Adj (w i j) x := by
  intro e
  rcases (s.runs.line i a j b c x).mp e with rfl|rfl
  · exact s.apart a (by omega) hx
  exact s.apart a c hx

theorem leaf_clear {x y : T.V} (hx : x ∈ C) (hy : y ∈ C) : ¬ T.G.Adj x y := by
  intro e
  exact disjoint_left.mp s.outer (s.owners _ hx) (((leaf_adj (s.leaves hx)).mp e).symm ▸ hy)

end Host

structure PlanRows (T : Tree) (H : Finset T.V) (p : T.V → ℤ)
    (L S : ℕ) (u f : ℕ → ℕ) (r : ℕ → T.V) (w : ℕ → ℕ → T.V)
    (a b : ℕ → T.V) : Prop where
  old : ∀ v ∈ H, a (slot 2 p v) = v
  leaves : ∀ y ∈ ordinary L 2 S, b y = r (y-4)
  left : ∀ {x i j}, LeftCell L S u f x i j → a x = w i j
  right : ∀ {y i j}, RightCell L S y i j → b y = w i j

theorem Host.rows (s : Host T H C p L S D u f r w) :
    ∃ a b, PlanRows T H p L S u f r w a b := by
  letI : Nonempty T.V := ⟨T.R.root⟩
  have pick (x) : ∃ v, ∀ i j, LeftCell L S u f x i j → v = w i j := by
    by_cases h : x ∈ extras L 2 S u f
    · obtain ⟨i,j,m⟩ := left_cells h
      refine ⟨w i j,?_⟩
      intro k l n
      obtain ⟨rfl,rfl⟩ := m.depth s.scale s.repairs n rfl
      rfl
    exact ⟨T.R.root,fun _ _ z => (h z.extras_mem).elim⟩
  choose v hit using pick
  obtain ⟨a,old,at_left⟩ := s.extend_sites v
  have sel (y) : ∃ t, ∀ i j, RightCell L S y i j → t = w i j := by
    by_cases h : ∃ i j, RightCell L S y i j
    · obtain ⟨i,j,m⟩ := h
      refine ⟨w i j,?_⟩
      intro k l n
      obtain ⟨rfl,rfl⟩ := m.depth s.scale n rfl
      rfl
    exact ⟨T.R.root,fun _ _ z => (h ⟨_,_,z⟩).elim⟩
  choose t right using sel
  let b (y : ℕ) := if y ∈ ordinary L 2 S then r (y-4) else t y
  exact ⟨a,b,old,fun _ h => if_pos h,
    fun m => (at_left _ m.extras_mem).trans (hit _ _ _ m),
    fun m => (if_neg m.not_ordinary).trans (right _ _ _ m)⟩

#print axioms Host.rows

end Cut.MixOpen
