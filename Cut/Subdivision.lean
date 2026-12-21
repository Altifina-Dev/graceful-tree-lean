import Cut.Reduction
import Cut.Families
import G57.SkeletonLabeling

/-! An arbitrary subdivision can retain some degree-two vertices as original
vertices. The bound uses the minimal number of chains, so no regularity of
the lengths is needed. -/

namespace Cut
open G57

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Keep exactly the original vertices. A suppressed point is internal to a path. -/
def Subdivision (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℕ) : Prop :=
  ∃ K : Finset V, K.card = a + 1 ∧ ∀ x, x ∉ K → G.degree x = 2

/-- The kept vertices have a rooted tree of chains between them. The type
Suppression has positive lengths and bijections for edges and nonroot vertices. -/
theorem suppress (ht : G.IsTree) (hn : 2 ≤ Fintype.card V) {a : ℕ}
    (hs : Subdivision G a) :
    ∃ (R : Rooting V) (S : Suppression R), R.graph = G ∧
      Nat.card S.Kept = a+1 ∧ ∀ x, ¬S.keep x → G.degree x = 2 := by
  classical
  obtain ⟨K,hK,hi⟩ := hs
  obtain ⟨T⟩ := TreeSkeleton.exists_of_tree ht hn
  have hr : T.orient.root ∈ K := by
    by_contra he
    have := hi _ he
    rw [T.leaf] at this
    contradiction
  let S : Suppression T.orient := {
    keep := fun x => x ∈ K
    base := hr
    child := fun x hx => T.orient.unique_child_of_degree_two T.original x
      (fun he => hx (he.symm ▸ hr)) (hi x hx) }
  refine ⟨T.orient, S, T.original, ?_, hi⟩
  change Nat.card {x // x ∈ K} = a+1
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hK]

theorem minimal_subdivision (ht : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    Subdivision G (skeletonEdges G) := by
  have := skeleton_pos ht hn
  refine ⟨Finset.univ.filter (fun x => G.degree x ≠ 2), ?_, ?_⟩
  · unfold skeletonEdges at *
    omega
  · simp

theorem leaf_limit {a : ℕ} (hs : Subdivision G a) : leaves G ≤ a + 1 := by
  obtain ⟨K,hK,hi⟩ := hs
  rw [← hK]
  apply Finset.card_le_card
  intro x hx
  by_contra he
  have hd := (Finset.mem_filter.mp hx).2
  rw [hi x he] at hd
  contradiction

def LongSubdivisions : Prop :=
  ∃ D : ℕ, 0 < D ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℕ),
      G.IsTree → 2 ≤ Fintype.card V → Subdivision G a →
      D * a ^ 2 ≤ Fintype.card V - 1 → Alpha G

theorem subdivisions_iff : SmallLeaves.{u} ↔ LongSubdivisions.{u} := by
  constructor
  · intro h
    obtain ⟨D,hD,ha⟩ := alpha_of_leaf_count h
    refine ⟨D,hD,?_⟩
    intro V _ G _ a ht hn hs
    exact ha G a ht hn (leaf_limit hs)
  · rintro ⟨D,hD,ha⟩
    refine ⟨4*D, by omega, ?_⟩
    intro V _ G _ ht hn hb
    exact ha G _ ht hn (minimal_subdivision ht hn)
      ((skeleton_to_leaves G ht hn D).trans hb)

theorem alpha_one_chain (ht : G.IsTree) (hn : 2 ≤ Fintype.card V)
    (hm : skeletonEdges G = 1) : Alpha G := by
  classical
  obtain ⟨S⟩ := TreeSkeleton.exists_of_tree ht hn
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp (S.chain_count.trans hm)
  have hc : S.chains.length i = Fintype.card V - 1 := by
    have h := S.length_sum
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hne => False.elim (hne (hi j)))] at h
    exact h
  let f := fun k : Fin (S.chains.length i + 1) => S.chains.vertex i k
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨S.simple_path i, by rw [Fintype.card_fin]; omega⟩
  let g := Equiv.ofBijective f hb
  apply path ht (by omega) g.symm
  intro x y hxy
  obtain ⟨⟨j, k⟩, he⟩ := S.edgeEquiv.surjective ⟨s(x,y), hxy⟩
  have hji := hi j
  subst j
  let a : Fin (S.chains.length i + 1) := ⟨k, k.isLt.trans (Nat.lt_succ_self _)⟩
  let b : Fin (S.chains.length i + 1) := ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
  have h : s(g a, g b) = s(x,y) := (S.edge_value i k).symm.trans (congrArg Subtype.val he)
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    rw [g.symm_apply_apply, g.symm_apply_apply]
  · right
    rw [g.symm_apply_apply, g.symm_apply_apply]

theorem alpha_two_leaves (ht : G.IsTree) (hn : 2 ≤ Fintype.card V)
    (hf : leaves G = 2) : Alpha G := by
  have hb := skeleton_bound ht hn
  have hp := skeleton_pos ht hn
  exact alpha_one_chain ht hn (by omega)

end Cut

#print axioms Cut.suppress
#print axioms Cut.subdivisions_iff
#print axioms Cut.alpha_two_leaves
