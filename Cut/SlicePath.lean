import Cut.SlicePlaced
import Cut.SliceSplit

/-!
The initial path is closed because it is closed under the parent
map. Subsequent prescribed batches all belong to one color class.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh Piles
open scoped Classical

variable {V : Type*} {R : Rooting V} {w x : V} {A H F : Finset V} {χ : V → Bool}

theorem different (p : Compress.Proper R χ) {u v : V} (a : R.graph.Adj u v) : χ u ≠ χ v := by
  rcases R.adj_iff.mp a with ⟨ne,e|e⟩
  · have eq := p u (R.ne_root ne e)
    rw [e] at eq
    rw [eq]
    cases χ u <;> decide
  have eq := p v (R.ne_root ne.symm e)
  rw [e] at eq
  rw [eq]
  cases χ v <;> decide

theorem single_side (p : Compress.Proper R χ) (sub : F ⊆ side A χ (χ R.root)) :
    Apart R F := by
  intro u hu v hv e
  exact different p e ((side_mem.mp (sub hu)).2.trans (side_mem.mp (sub hv)).2.symm)

theorem one_neighbor (old : Closed R H) (no : x ∉ H) {u v : V}
    (hu : u ∈ near R H x) (hv : v ∈ near R H x) : u = v :=
  card_le_one.mp (old _ no) u hu v hv

theorem Stable.closed (h : Stable R H) : Closed R H := by
  intro v hv
  have point (y) (hy : y ∈ near R H v) : R.parent v = y := by
    obtain ⟨m,e⟩ := mem_near.mp hy
    exact (R.adj_iff.mp e).2.resolve_right (fun g => hv (g ▸ h y m))
  exact card_le_one.mpr (fun u hu z hz => (point u hu).symm.trans (point z hz))

structure Path (R : Rooting V) (w x : V) (χ : V → Bool) : Prop where
  first : R.parent w = R.root
  second : R.parent x = w
  apart : w ≠ R.root ∧ x ≠ w ∧ x ≠ R.root
  proper : Compress.Proper R χ

theorem Path.color (p : Path R w x χ) : χ x = χ R.root := by
  have a := p.proper w p.apart.1
  have b := p.proper x p.apart.2.2
  rw [p.first] at a
  rw [p.second] at b
  rw [a,b,Bool.not_not]

theorem Path.start (p : Path R w x χ) (S : ℤ) (A : Finset V) :
    ∃ H f, Placed S R w x A χ false H f ∧ Closed R H ∧ Budget R H 3 := by
  let J : Finset V := {R.root,w,x}
  let f (z : V) : Slot := if z = R.root then zero else if z = w then ⟨true,0⟩ else ⟨false,2⟩
  have a : f R.root = zero := if_pos rfl
  have b : f w = ⟨true,0⟩ := by simp [f,p.apart.1]
  have c : f x = ⟨false,2⟩ := by simp [f,p.apart.2.1,p.apart.2.2]
  have members (z : V) (hz : z ∈ J) : z = R.root ∨ z = w ∨ z = x := by simpa [J] using hz
  have edges (z : V) (hz : z ∈ arcs R J) : z = w ∨ z = x :=
    (members _ (mem_arcs.mp hz).1).resolve_left (mem_arcs.mp hz).2.1
  have good : Clean R J f := by
    constructor
    · intro u hu v hv e
      rcases members u hu with rfl|rfl|rfl <;> rcases members v hv with rfl|rfl|rfl <;>
        first | rfl | simp [a,b,c,zero] at e
    intro u hu v hv e
    rcases edges u hu with rfl|rfl <;> rcases edges v hv with rfl|rfl <;>
      first | rfl | simp [edgeCost,p.first,p.second,a,b,c,zero,cost] at e
  have stable : Stable R J := by
    intro z hz
    rcases members z hz with rfl|rfl|rfl <;> simp [J,R.fixed,p.first,p.second]
  have size : J.card ≤ 3 := by
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    exact (card_insert_le _ _).trans (by rw [card_singleton])
  refine ⟨J,f,⟨good,⟨by simp [J],a⟩,⟨by simp [J],b⟩,⟨by simp [J],c⟩,?_⟩,
    stable.closed,by unfold Budget; omega⟩
  intro v hv u h k
  exact (k (((members v hv).resolve_left u).resolve_left h)).elim

end Cut.Slice
