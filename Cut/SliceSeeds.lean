import Cut.SliceEdges

/-!
Each added seed can pay for one new component outside the old
closed set. A forced vertex must touch an earlier new vertex,
so no additional component is needed. The same count controls
the number of new neighbors seen at one step.
-/

namespace Cut.Slice

open G57 Finset
open scoped Classical

variable {V C : Type*} {R : Rooting V} {H F : Finset V} {x : V} {k : ℕ}

theorem arcs_lt (R : Rooting V) (h : F.Nonempty) : (arcs R F).card < F.card := by
  obtain ⟨v,hv,m⟩ := exists_min_image F R.depth h
  apply card_lt_card
  refine ⟨arcs_sub _ _,fun h' => ?_⟩
  have t := mem_arcs.mp (h' hv)
  exact (R.fall v t.2.1).not_ge (m _ t.2.2)

theorem Budget.force (h : Budget R F k) (hx : x ∉ F) (a : 2 ≤ (near R F x).card) :
    Budget R (insert x F) k := by
  have := arcs_growth R hx
  unfold Budget at *
  rw [card_insert_of_notMem hx]
  omega

noncomputable def piece (H F : Finset V) (tag : V → C) (c : C) :=
  F.filter (fun v => v ∉ H ∧ tag v = c)

theorem mem_piece {tag : V → C} {c : C} :
    x ∈ piece H F tag c ↔ x ∈ F ∧ x ∉ H ∧ tag x = c := mem_filter

def Partitioned (R : Rooting V) (H : Finset V) (tag : V → C) :=
  ∀ x y, x ∉ H → y ∉ H → R.graph.Adj x y → tag x = tag y

def Seeds (R : Rooting V) (H F : Finset V) (tag : V → C) (b : ℕ) :=
  ∀ c, (piece H F tag c).card ≤ (arcs R (piece H F tag c)).card + b

variable {tag : V → C} {b : ℕ}

theorem Seeds.step (h : Seeds R H F tag b) (old : Closed R H) (sub : H ⊆ F)
    (part : Partitioned R H tag) (hx : x ∉ F) (a : 2 ≤ (near R F x).card) :
    (near R F x).card ≤ b + 1 ∧ Seeds R H (insert x F) tag b := by
  let P := piece H F tag (tag x)
  have no : x ∉ H := fun e => hx (sub e)
  have new : x ∉ P := fun e => hx (mem_piece.mp e).1
  have cmp : (near R F x).card ≤ 1 + (near R P x).card := by
    have cut : near R F x ⊆ near R H x ∪ near R P x := by
      intro v hv
      obtain ⟨mem,adj⟩ := mem_near.mp hv
      by_cases yes : v ∈ H
      · exact mem_union_left _ (mem_near.mpr ⟨yes,adj⟩)
      exact mem_union_right _ (mem_near.mpr
        ⟨mem_piece.mpr ⟨mem,yes,(part x v no yes adj).symm⟩,adj⟩)
    exact (card_le_card cut).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (old x no) _))
  have low : P.card ≤ (arcs R P).card + b := h _
  have rise := arcs_growth R new
  have top := arcs_lt R (insert_nonempty x P)
  rw [card_insert_of_notMem new] at top
  refine ⟨by omega,?_⟩
  intro c
  by_cases eq : tag x = c
  · subst c
    have here : piece H (insert x F) tag (tag x) = insert x P := by
      ext v
      simp only [mem_piece,mem_insert,P]
      by_cases e : v = x
      · simp [e,no]
      simp [e]
    rw [here,card_insert_of_notMem new]
    omega
  have there : piece H (insert x F) tag c = piece H F tag c := by
    ext v
    simp only [mem_piece,mem_insert]
    by_cases e : v = x
    · simp [e,eq]
    simp [e]
  rw [there]
  exact h _

end Cut.Slice
