import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! A parent map records a finite tree, with an arbitrary choice of root.
Depth is only required to decrease strictly, so it remains valid after suppression. -/

namespace G57

open SimpleGraph

structure Rooting (V : Type*) where
  root : V
  parent : V → V
  depth : V → ℕ
  fixed : parent root = root
  fall : ∀ x, x ≠ root → depth (parent x) < depth x

namespace Rooting

variable {V : Type*} (R : Rooting V)

def graph : SimpleGraph V := SimpleGraph.fromRel (fun x y => R.parent x = y)

theorem adj_iff {x y : V} :
    R.graph.Adj x y ↔ x ≠ y ∧ (R.parent x = y ∨ R.parent y = x) := Iff.rfl

theorem ne_root {x y : V} (hne : x ≠ y) (he : R.parent x = y) : x ≠ R.root := by
  rintro rfl
  exact hne (R.fixed.symm.trans he)

theorem adj_parent {x : V} (h : x ≠ R.root) : R.graph.Adj x (R.parent x) := by
  refine R.adj_iff.mpr ⟨?_, Or.inl rfl⟩
  intro he
  exact (R.fall x h).ne (congrArg R.depth he.symm)

theorem connected : R.graph.Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨R.root, fun x => ?_⟩
  induction x using WellFounded.induction (measure R.depth).wf with
  | h x ih =>
    by_cases hx : x = R.root
    · subst x
      exact .rfl
    · exact (ih (R.parent x) (R.fall x hx)).trans (R.adj_parent hx).symm.reachable

/-- Each edge is indexed by the endpoint further from the root. -/
abbrev Index := {v : V // v ≠ R.root}

def edge (v : R.Index) : R.graph.edgeSet :=
  ⟨s(v.val, R.parent v.val), R.adj_parent v.property⟩

theorem edge_bijective : Function.Bijective R.edge := by
  constructor
  · intro x y he
    have h : s(x.val, R.parent x.val) = s(y.val, R.parent y.val) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
    · exact Subtype.ext h₁
    · have hlt := R.fall x x.property
      rw [h₂, h₁] at hlt
      exact False.elim (lt_asymm hlt (R.fall y y.property))
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      rcases R.adj_iff.mp he with ⟨hne, hp | hp⟩
      · refine ⟨⟨x, R.ne_root hne hp⟩, Subtype.ext ?_⟩
        change s(x, R.parent x) = s(x,y)
        rw [hp]
      · refine ⟨⟨y, R.ne_root hne.symm hp⟩, Subtype.ext ?_⟩
        change s(y, R.parent y) = s(x,y)
        rw [hp, Sym2.eq_swap]

noncomputable def edgeEquiv : R.Index ≃ R.graph.edgeSet :=
  Equiv.ofBijective R.edge R.edge_bijective

theorem card_index [Fintype V] [Fintype R.Index] :
    Fintype.card R.Index = Fintype.card V - 1 := by
  classical
  unfold Index
  rw [Fintype.card_subtype_compl (· = R.root), Fintype.card_subtype_eq]

theorem isTree [Fintype V] : R.graph.IsTree := by
  classical
  letI : Nonempty V := ⟨R.root⟩
  apply isTree_iff_connected_and_card.mpr
  refine ⟨R.connected, ?_⟩
  rw [← Nat.card_congr R.edgeEquiv, Nat.card_eq_fintype_card, R.card_index,
    Nat.card_eq_fintype_card, Nat.sub_add_cancel Fintype.card_pos]

private theorem shorter {T : SimpleGraph V} {x r : V} (p : T.Walk x r)
    (hp : p.IsPath) (hne : x ≠ r) :
    ∃ y, T.Adj x y ∧ ∃ q : T.Walk y r, q.IsPath ∧ q.length + 1 = p.length := by
  cases p with
  | nil => exact False.elim (hne rfl)
  | cons ha q => exact ⟨_, ha, q, (Walk.cons_isPath_iff _ _).mp hp |>.1, rfl⟩

/-- Orient a tree toward any chosen vertex using the unique paths to it.
Connectedness and minimality of a tree exclude any missing edges. -/
theorem exists_graph {T : SimpleGraph V} (ht : T.IsTree) (r : V) :
    ∃ R : Rooting V, R.root = r ∧ R.graph = T := by
  classical
  choose p hp hu using fun x => ht.existsUnique_path x r
  have hex : ∀ x, ∃ y, (x = r → y = r) ∧ (x ≠ r →
      T.Adj x y ∧ (p y).length < (p x).length) := by
    intro x
    by_cases hx : x = r
    · exact ⟨r, fun _ => rfl, fun hn => False.elim (hn hx)⟩
    · obtain ⟨y, hadj, q, hq, hlen⟩ := shorter (p x) (hp x) hx
      rw [hu y q hq] at hlen
      exact ⟨y, fun h => False.elim (hx h), fun _ => ⟨hadj, by omega⟩⟩
  choose f hfix hstep using hex
  let R : Rooting V :=
    ⟨r, f, fun x => (p x).length, hfix r rfl, fun x hx => (hstep x hx).2⟩
  have hsub : R.graph ≤ T := by
    intro x y hxy
    rcases R.adj_iff.mp hxy with ⟨hne, hp' | hp'⟩
    · rw [← hp']
      exact (hstep x (R.ne_root hne hp')).1
    · rw [← hp']
      exact (hstep y (R.ne_root hne.symm hp')).1.symm
  exact ⟨R, rfl, le_antisymm hsub
    ((isTree_iff_minimal_connected.mp ht).le_of_le R.connected hsub)⟩

end Rooting

end G57
