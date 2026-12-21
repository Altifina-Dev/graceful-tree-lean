import G57.SkeletonDecomposition
import G57.Rainbow
import Mathlib.Logic.Equiv.Option

/-! A subdivision uses a fixed finite set of chains. Index each edge by
its starting vertex, with edges directed toward the root. The root has
no outgoing edge and receives the extra position `none`. -/

namespace G57

abbrev SkeletonShape (m : ℕ) := Fin m → Option (Fin m)

def SkeletonShape.Rooted {m : ℕ} (p : SkeletonShape m) : Prop :=
  ∃ d : Fin m → ℕ, ∀ i j, p i = some j → d j < d i

structure ChainLengths (m : ℕ) where
  len : Fin m → ℕ
  pos : ∀ i, 0 < len i

namespace ChainLengths

variable {m : ℕ} (L : ChainLengths m)

def order := (∑ i, L.len i) + 1

abbrev Slot := Σ i : Fin m, Fin (L.len i)
abbrev Position := Option L.Slot

def tip : Option (Fin m) → L.Position
  | none => none
  | some i => some ⟨i, 0, L.pos i⟩

def next (p : SkeletonShape m) : L.Slot → L.Position
  | ⟨i, k⟩ =>
    if h : k.val + 1 < L.len i then some ⟨i, k.val + 1, h⟩ else L.tip (p i)

def Labeled (p : SkeletonShape m) (n : ℕ) : Prop :=
  ∃ (f : L.Position ≃ Fin n) (d : L.Slot ≃ Fin (n - 1)), ∀ z,
    (((f (some z)).val : ℤ) - (f (L.next p z)).val).natAbs = (d z).val + 1

end ChainLengths

namespace TreeSkeleton

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  (S : TreeSkeleton T) {m : ℕ} (e : Fin m ≃ S.chains.Chain)

noncomputable def lengths : ChainLengths m :=
  ⟨fun i => S.chains.length (e i), fun i => S.chains.length_pos (e i)⟩

noncomputable def shape : SkeletonShape m := by
  classical
  exact fun i =>
    if h : S.chains.reduced.parent (e i).val ≠ S.chains.reduced.root then
      some (e.symm ⟨_, h⟩) else none

theorem rooted : SkeletonShape.Rooted (S.shape e) := by
  classical
  refine ⟨fun i => S.chains.reduced.depth (e i).val, ?_⟩
  intro i j h
  unfold shape at h
  split_ifs at h with hd
  · have hj := Option.some.inj h
    dsimp only
    rw [← hj, e.apply_symm_apply]
    exact S.chains.reduced.fall _ (e i).property

theorem order_eq : (S.lengths e).order = Fintype.card V := by
  classical
  have hc : (∑ i, S.chains.length (e i)) = ∑ i, S.chains.length i := e.sum_comp _
  letI : Nonempty V := ⟨S.orient.root⟩
  change (∑ i, S.chains.length (e i)) + 1 = _
  rw [hc, S.length_sum, Nat.sub_add_cancel Fintype.card_pos]

noncomputable def slots : (S.lengths e).Slot ≃ S.chains.Slot :=
  Equiv.sigmaCongrLeft (β := fun i => Fin (S.chains.length i)) e

noncomputable def vertices : (S.lengths e).Position ≃ V := by
  classical
  exact ((S.slots e).trans S.chains.vertexEquiv).optionCongr.trans
    (Equiv.optionSubtypeNe S.orient.root)

theorem vertices_some (i : Fin m) (k : Fin ((S.lengths e).len i)) :
    S.vertices e (some ⟨i,k⟩) = S.chains.vertex (e i) k := rfl

theorem vertices_tip (i : Fin m) :
    S.vertices e ((S.lengths e).tip (S.shape e i)) =
      (S.chains.reduced.parent (e i).val).val := by
  classical
  unfold shape
  split_ifs with h
  · rw [ChainLengths.tip, S.vertices_some, e.apply_symm_apply]
    rfl
  · rw [not_not.mp h]
    rfl

theorem vertices_next (i : Fin m) (k : Fin ((S.lengths e).len i)) :
    S.vertices e ((S.lengths e).next (S.shape e) ⟨i,k⟩) =
      S.chains.vertex (e i) (k.val + 1) := by
  rw [ChainLengths.next]
  split_ifs with h
  · rfl
  · have he : k.val + 1 = S.chains.length (e i) := le_antisymm k.isLt (le_of_not_gt h)
    rw [S.vertices_tip, he, S.chains.finish]

noncomputable def edges : (S.lengths e).Slot ≃ T.edgeSet :=
  (S.slots e).trans S.edgeEquiv

theorem edges_apply (z : (S.lengths e).Slot) :
    (S.edges e z).val = s(S.vertices e (some z),
      S.vertices e ((S.lengths e).next (S.shape e) z)) := by
  obtain ⟨i,k⟩ := z
  rw [S.vertices_some, S.vertices_next]
  exact S.edge_value (e i) k

/-- Chain labels and the original graceful labels can be transported in
either direction, including their bijections on unordered edges. -/
theorem graceful_iff :
    Graceful T ↔ (S.lengths e).Labeled (S.shape e) (Fintype.card V) := by
  constructor
  · rintro ⟨f, d, h⟩
    refine ⟨(S.vertices e).trans f, (S.edges e).trans d, fun z => ?_⟩
    have hz := S.edges_apply e z
    have ha := (S.edges e z).property
    rw [hz] at ha
    have hd : (⟨_, ha⟩ : T.edgeSet) = S.edges e z := Subtype.ext hz.symm
    have h' := h _ _ (T.mem_edgeSet.mp ha)
    rw [hd] at h'
    exact h'
  · rintro ⟨f, d, h⟩
    let g := (S.vertices e).symm.trans f
    let b := (S.edges e).symm.trans d
    have h' (t : T.edgeSet) : edgeLength g t.val = (b t).val + 1 := by
      obtain ⟨z, rfl⟩ := (S.edges e).surjective t
      rw [S.edges_apply e, edgeLength_mk]
      simp only [g, b, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact h z
    exact ⟨g, b, fun x y hxy => h' ⟨s(x,y), T.mem_edgeSet.mpr hxy⟩⟩

end TreeSkeleton

/-- Extract a fixed-size description, independent of the ambient vertex type. -/
theorem subdivision_encoding {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (ht : T.IsTree) (hn : 2 ≤ Fintype.card V)
    {m : ℕ} (hm : skeletonEdges T = m) :
    ∃ (p : SkeletonShape m) (L : ChainLengths m), SkeletonShape.Rooted p ∧
      L.order = Fintype.card V ∧ (Graceful T ↔ L.Labeled p L.order) := by
  classical
  obtain ⟨S⟩ := TreeSkeleton.exists_of_tree ht hn
  let e := (Fintype.equivFinOfCardEq (S.chain_count.trans hm)).symm
  exact ⟨S.shape e, S.lengths e, S.rooted e, S.order_eq e,
    by rw [S.order_eq e]; exact S.graceful_iff e⟩

end G57
