import Cut.MixSupplyComponents
import Cut.MixSupplyColors

/-!
A linear supply of components yields a fixed order and a common
parent map on that finite index set. The root index is included in
the code, so every marked attachment is preserved.
-/

namespace Cut.MixSupply
open G57 Slice Filter Finset
open scoped Classical

namespace Tree
variable (T : Tree)

def shape (x : T.V) {k : ℕ} (a : Fin k × (Fin k → Fin k)) :=
  ∃ e : Fin k ≃ ↥(T.subtree x), (e a.1).val = x ∧
    ∀ j, j ≠ a.1 → T.R.parent (e j).val = (e (a.2 j)).val

theorem some_shape (x : T.V) {k : ℕ} (eq : (T.subtree x).card = k) :
    ∃ a : Fin k × (Fin k → Fin k), T.shape x a := by
  let e := (Fintype.equivFinOfCardEq
    (show Fintype.card ↥(T.subtree x) = k by rw [Fintype.card_coe,eq])).symm
  let r := e.symm ⟨x,T.mem_subtree.mpr .self⟩
  have root : (e r).val = x := congrArg Subtype.val (e.apply_symm_apply _)
  have pick (j : Fin k) : ∃ t, j ≠ r → T.R.parent (e j).val = (e t).val := by
    by_cases h : j = r
    · exact ⟨r,fun g => (g h).elim⟩
    have ne : (e j).val ≠ x := fun v =>
      h (e.injective (Subtype.ext (v.trans root.symm)))
    have mem := T.mem_subtree.mpr ((T.mem_subtree.mp (e j).property).up ne)
    exact ⟨e.symm ⟨_,mem⟩,fun _ => (congrArg Subtype.val (e.apply_symm_apply ⟨_,mem⟩)).symm⟩
  choose p hp using pick
  exact ⟨(r,p),e,root,hp⟩

end Tree

variable {T : Family} {H : Sets T}

theorem bounded_copies (a : Mixed T) (h : Hubs T H)
    (many : Linear (orders T) (fun i => ((T i).roots (H i)).card)) :
    ∃ D : ℕ, Linear (orders T) (fun i =>
      (((T i).copies (H i)).filter (fun x => ((T i).subtree x).card ≤ D)).card) := by
  have clean : Linear (orders T) (fun i => ((T i).copies (H i)).card) := by
    refine many.keep h.tiny (Eventually.of_forall ?_)
    intro i
    have := (T i).dirty (H i)
    have := le_card_sdiff ((T i).copies (H i)) ((T i).roots (H i))
    omega
  apply fixed_cut
  intro f g
  let bad (i : ℕ) := ((T i).copies (H i)).filter
    (fun x => ¬ ((T i).subtree x).card ≤ f i)
  have lost : Tiny (orders T) (fun i => (bad i).card) := by
    refine disjoint_loss a g ?_
    intro i
    have le : ∑ _x ∈ bad i, f i ≤ ∑ x ∈ bad i, ((T i).subtree x).card :=
      sum_le_sum fun _ m => (lt_of_not_ge (mem_filter.mp m).2).le
    rw [sum_const,smul_eq_mul,mul_comm] at le
    exact (le.trans (sum_le_sum_of_subset (filter_subset _ _))).trans ((T i).packed (H i))
  refine clean.keep lost (Eventually.of_forall ?_)
  intro i
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  by_cases le : ((T i).subtree x).card ≤ f i
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,le⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hx,le⟩)

theorem identical_copies (a : Mixed T) (h : Hubs T H)
    (many : Linear (orders T) (fun i => ((T i).roots (H i)).card)) :
    ∃ (k : ℕ) (p : Fin k × (Fin k → Fin k)) (s : Sets T), 2 ≤ k ∧
      Linear (orders T) (fun i => (s i).card) ∧
      ∀ i, ∀ x ∈ s i, x ∈ (T i).copies (H i) ∧ (T i).shape x p := by
  obtain ⟨D,large⟩ := bounded_copies a h many
  let small (i : ℕ) := ((T i).copies (H i)).filter
    (fun x => ((T i).subtree x).card ≤ D)
  obtain ⟨k,common⟩ := finite_choice small large
    (fun i x (k : Fin (D+1)) => ((T i).subtree x).card = k.val)
    (fun _ _ m => ⟨⟨_,Nat.lt_succ_of_le (mem_filter.mp m).2⟩,rfl⟩)
  let same (i : ℕ) := (small i).filter (fun x => ((T i).subtree x).card = k.val)
  have sameMany : Linear (orders T) (fun i => (same i).card) := by
    convert common using 1
    funext i
    unfold same
    congr 2
  obtain ⟨p,linear⟩ := finite_choice same sameMany
    (fun i x (p : Fin k.val × (Fin k.val → Fin k.val)) => (T i).shape x p)
    (fun i x m => (T i).some_shape x (mem_filter.mp m).2)
  obtain ⟨i,hi⟩ := (sameMany.grows a.grows 1).exists
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (same i).card from hi)
  obtain ⟨sx,eq⟩ := mem_filter.mp hx
  have two := (T i).copy_nontrivial (mem_filter.mp sx).1
  refine ⟨k.val,p,fun j => (same j).filter (fun y => (T j).shape y p),eq ▸ two,linear,?_⟩
  intro j y hy
  obtain ⟨m,b⟩ := mem_filter.mp hy
  exact ⟨(mem_filter.mp (mem_filter.mp m).1).1,b⟩

#print axioms identical_copies

end Cut.MixSupply
