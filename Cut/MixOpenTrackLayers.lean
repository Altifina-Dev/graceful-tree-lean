import Cut.MixOpenTrackSparse
import Cut.SliceSeeds

/-!
The two layers round any selected path are closed. To see this,
count the internal edges after adjoining any set of neighbors.
Each new vertex brings an edge until the extension is complete.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H F : Finset T.V} {L G D t i : ℕ} {z : ℕ → T.V}

def Whole (T : Tree) (F : Finset T.V) := F.card ≤ (arcs T.R F).card + 1

theorem Whole.closed (h : Whole T F) : Closed T.R F := by
  intro x hx
  have := arcs_growth T.R hx
  have top := arcs_lt T.R (insert_nonempty x F)
  rw [card_insert_of_notMem hx] at top
  unfold Whole at h
  omega

theorem Whole.step (h : Whole T F) {x y : T.V} (hy : y ∈ F) (e : T.G.Adj x y) :
    Whole T (insert x F) := by
  by_cases hx : x ∈ F
  · rw [insert_eq_of_mem hx]
    exact h
  have m : y ∈ near T.R F x :=
    mem_near.mpr ⟨hy,by rw [T.based.graph]; exact e⟩
  have := card_pos.mpr (show (near T.R F x).Nonempty from ⟨y,m⟩)
  have := arcs_growth T.R hx
  unfold Whole at *
  rw [card_insert_of_notMem hx]
  omega

theorem Whole.extend (h : Whole T F) (u : H ⊆ T.grow F) :
    Whole T (H ∪ F) := by
  induction H using Finset.induction_on with
  | empty => simpa using h
  | @insert x s hx ih =>
    rw [insert_union]
    have w := ih ((subset_insert x s).trans u)
    rcases Tree.mem_grow.mp (u (mem_insert_self _ _)) with m|⟨y,hy,e⟩
    · rw [insert_eq_of_mem (mem_union_right s m)]
      exact w
    exact w.step (mem_union_right _ hy) e.symm

theorem Whole.grow (h : Whole T F) : Whole T (T.grow F) := by
  have g := h.extend (Subset.refl (T.grow F))
  rw [union_eq_left.mpr (show F ⊆ T.grow F from subset_union_left)] at g
  exact g

noncomputable def line (T : Tree) (z : ℕ → T.V) (k i : ℕ) :=
  (range (k+1)).image (dot T z i)

noncomputable def layers (T : Tree) (z : ℕ → T.V) (L i : ℕ) :=
  T.grow (T.grow (line T z (2*L) i))

noncomputable def fringe (T : Tree) (z : ℕ → T.V) (L t : ℕ) :=
  (range t).biUnion (layers T z L)

theorem layers_inside {x : T.V} (h : x ∈ T.grow (line T z (2*L) i)) :
    ∃ k ≤ 2*L, T.Reach 1 (dot T z i k) x := by
  rcases Tree.mem_grow.mp h with m|⟨y,m,e⟩
  · obtain ⟨k,a,rfl⟩ := mem_image.mp m
    exact ⟨_,Nat.le_of_lt_succ (mem_range.mp a),.self _ _ _⟩
  obtain ⟨k,a,rfl⟩ := mem_image.mp m
  exact ⟨_,Nat.le_of_lt_succ (mem_range.mp a),.one e⟩

theorem layers_reach {x : T.V} (h : x ∈ layers T z L i) :
    ∃ k ≤ 2*L, T.Reach 2 (dot T z i k) x := by
  rcases Tree.mem_grow.mp h with m|⟨y,m,e⟩
  · obtain ⟨k,a,b⟩ := layers_inside m
    exact ⟨_,a,b.extend (by decide)⟩
  obtain ⟨k,a,b⟩ := layers_inside m
  exact ⟨_,a,b.step (.inr e)⟩

namespace Tracks
variable (c : Tracks T H L G D t z)
include c

theorem line_whole (hi : i < t) (k) (hk : k ≤ 2*L) :
    Whole T (line T z k i) := by
  induction k with
  | zero => simp [Whole,line]
  | succ k ih =>
    have here : dot T z i k ∈ line T z k i :=
      mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_self _))
    have step := (ih (by omega)).step here ((c.route i hi).next _ hk).symm
    rw [line,range_add_one,image_insert]
    exact step

theorem closed : Closed T.R (fringe T z L t) := by
  intro x hx
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨m,e⟩ := mem_near.mp ha
  obtain ⟨n,f⟩ := mem_near.mp hb
  obtain ⟨i,p,s⟩ := mem_biUnion.mp m
  obtain ⟨j,q,u⟩ := mem_biUnion.mp n
  obtain ⟨k,g,d⟩ := layers_reach s
  obtain ⟨l,h,r⟩ := layers_reach u
  have same : i = j := by
    rw [T.based.graph] at e f
    apply c.apart i (mem_range.mp p) j (mem_range.mp q) k g l h
    exact ((d.step (.inr e.symm)).append (r.step (.inr f.symm)).flip).extend (by decide)
  subst j
  have no : x ∉ layers T z L i := fun h => hx (mem_biUnion.mpr ⟨_,p,h⟩)
  have old := (c.line_whole (mem_range.mp p) _ le_rfl).grow.grow.closed x no
  exact card_le_one.mp old _ (mem_near.mpr ⟨s,e⟩) _ (mem_near.mpr ⟨u,f⟩)

end Tracks

#print axioms Tracks.closed

end Cut.MixOpen
