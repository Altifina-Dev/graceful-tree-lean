import G57.SkeletonRoot

/-! Skipping vertices with one child. For each edge of the resulting tree,
the corresponding chain runs from its lower endpoint up to the first
retained ancestor. Counting a chain without its top vertex makes the
chains partition the nonroot vertices, hence also the edges. -/

namespace G57

variable {V : Type*}

namespace Rooting

theorem reaches (R : Rooting V) (x : V) : ∃ k : ℕ, 0 < k ∧ R.parent^[k] x = R.root := by
  induction x using WellFounded.induction (measure R.depth).wf with
  | h x ih =>
    by_cases hx : x = R.root
    · subst x
      exact ⟨1, Nat.one_pos, R.fixed⟩
    · obtain ⟨k, _, hk⟩ := ih (R.parent x) (R.fall x hx)
      exact ⟨k + 1, Nat.succ_pos _, hk⟩

theorem depth_le (R : Rooting V) (x : V) (k : ℕ) :
    R.depth (R.parent^[k] x) ≤ R.depth x := by
  induction k generalizing x with
  | zero => exact le_rfl
  | succ k ih =>
    apply le_trans (ih (R.parent x))
    by_cases hx : x = R.root
    · rw [hx, R.fixed]
    · exact (R.fall x hx).le

theorem depth_lt (R : Rooting V) {x : V} (hx : x ≠ R.root) {k : ℕ} (hk : 0 < k) :
    R.depth (R.parent^[k] x) < R.depth x := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl _ hk)
  | succ k => exact lt_of_le_of_lt (R.depth_le (R.parent x) k) (R.fall x hx)

end Rooting

structure Suppression (R : Rooting V) where
  keep : V → Prop
  base : keep R.root
  child : ∀ x, ¬keep x → ∃! y, R.parent y = x

namespace Suppression

variable {R : Rooting V} (S : Suppression R)

abbrev Kept := {v : V // S.keep v}

def baseVertex : S.Kept := ⟨R.root, S.base⟩

theorem hit (x : S.Kept) : ∃ k : ℕ, 0 < k ∧ S.keep (R.parent^[k] x.val) := by
  obtain ⟨k, hk, hr⟩ := R.reaches x.val
  exact ⟨k, hk, hr.symm ▸ S.base⟩

open scoped Classical in
noncomputable def steps (x : S.Kept) : ℕ := Nat.find (S.hit x)

theorem steps_spec (x : S.Kept) :
    0 < S.steps x ∧ S.keep (R.parent^[S.steps x] x.val) := by
  classical
  exact Nat.find_spec (S.hit x)

theorem skipped (x : S.Kept) {k : ℕ} (hk : 0 < k) (hk' : k < S.steps x) :
    ¬ S.keep (R.parent^[k] x.val) := by
  classical
  exact fun h => Nat.find_min (S.hit x) hk' ⟨hk, h⟩

noncomputable def reduced : Rooting S.Kept where
  root := S.baseVertex
  parent x := ⟨R.parent^[S.steps x] x.val, (S.steps_spec x).2⟩
  depth x := R.depth x.val
  fixed := Subtype.ext (Function.iterate_fixed R.fixed _)
  fall x hx := R.depth_lt (fun he => hx (Subtype.ext he)) (S.steps_spec x).1

theorem reduced_tree [Fintype S.Kept] : S.reduced.graph.IsTree := S.reduced.isTree

/-- Chains are indexed by edges of the reduced tree, oriented towards the root. -/
abbrev Chain := S.reduced.Index

noncomputable def length (i : S.Chain) : ℕ := S.steps i.val

def vertex (i : S.Chain) (k : ℕ) : V := R.parent^[k] i.val.val

theorem length_pos (i : S.Chain) : 0 < S.length i := (S.steps_spec i.val).1

theorem start (i : S.Chain) : S.vertex i 0 = i.val.val := rfl

theorem step (i : S.Chain) (k : ℕ) :
    S.vertex i (k+1) = R.parent (S.vertex i k) := Function.iterate_succ_apply' _ _ _

theorem finish (i : S.Chain) :
    S.vertex i (S.length i) = (S.reduced.parent i.val).val := rfl

theorem interior (i : S.Chain) {k : ℕ} (hk : 0 < k) (hk' : k < S.length i) :
    ¬ S.keep (S.vertex i k) := S.skipped i.val hk hk'

theorem vertex_ne_root (i : S.Chain) {k : ℕ} (hk : k < S.length i) :
    S.vertex i k ≠ R.root := by
  intro he
  cases k with
  | zero => exact i.property (Subtype.ext he)
  | succ k => exact S.interior i (Nat.succ_pos _) hk (he.symm ▸ S.base)

theorem adjacent (i : S.Chain) {k : ℕ} (hk : k < S.length i) :
    R.graph.Adj (S.vertex i k) (S.vertex i (k+1)) := by
  rw [S.step]
  exact R.adj_parent (S.vertex_ne_root i hk)

theorem vertex_unique (i j : S.Chain) {k l : ℕ} (hk : k < S.length i)
    (hl : l < S.length j) (he : S.vertex i k = S.vertex j l) :
    i = j ∧ k = l := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => exact ⟨Subtype.ext (Subtype.ext he), rfl⟩
    | succ l => exact False.elim (S.interior j (Nat.succ_pos _) hl (he ▸ i.val.property))
  | succ k ih =>
    cases l with
    | zero => exact False.elim (S.interior i (Nat.succ_pos _) hk (he.symm ▸ j.val.property))
    | succ l =>
      have hchild := S.child _ (S.interior i (Nat.succ_pos _) hk)
      have he' : S.vertex i k = S.vertex j l :=
        hchild.unique (S.step i k).symm ((S.step j l).symm.trans he.symm)
      obtain ⟨hij, hkl⟩ := ih (by omega) (by omega) he'
      exact ⟨hij, congrArg Nat.succ hkl⟩

/-- A nonroot vertex lies either at the start of its chain or directly
above the vertex supplied by its unique child. -/
theorem vertex_exists [Fintype V] (x : V) (hx : x ≠ R.root) :
    ∃ (i : S.Chain) (k : ℕ), k < S.length i ∧ S.vertex i k = x := by
  let M := ∑ x, R.depth x
  induction x using WellFounded.induction (measure fun x => M - R.depth x).wf with
  | h x ih =>
    by_cases h : S.keep x
    · let i : S.Chain := ⟨⟨x, h⟩, fun he => hx (congrArg Subtype.val he)⟩
      exact ⟨i, 0, S.length_pos i, rfl⟩
    obtain ⟨y, hy, _⟩ := S.child x h
    have hyr : y ≠ R.root := by
      rintro rfl
      exact hx (hy.symm.trans R.fixed)
    have hlt : R.depth x < R.depth y := hy ▸ R.fall y hyr
    have hyM : R.depth y ≤ M :=
      Finset.single_le_sum (f := R.depth) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    obtain ⟨i, k, hk, he⟩ := ih y (show M - R.depth y < M - R.depth x by omega) hyr
    have hev : S.vertex i (k+1) = x := by rw [S.step, he, hy]
    refine ⟨i, k+1, ?_, hev⟩
    apply lt_of_le_of_ne hk
    intro heq
    rw [heq, S.finish] at hev
    exact h (hev ▸ (S.reduced.parent i.val).property)

abbrev Slot := Σ i : S.Chain, Fin (S.length i)

def place (p : S.Slot) : R.Index :=
  ⟨S.vertex p.1 p.2, S.vertex_ne_root p.1 p.2.isLt⟩

theorem place_bijective [Fintype V] : Function.Bijective S.place := by
  constructor
  · rintro ⟨i, k⟩ ⟨j, l⟩ he
    obtain ⟨rfl, hkl⟩ := S.vertex_unique i j k.isLt l.isLt (congrArg Subtype.val he)
    exact congrArg (Sigma.mk i) (Fin.ext hkl)
  · intro x
    obtain ⟨i, k, hk, he⟩ := S.vertex_exists x x.property
    exact ⟨⟨i, k, hk⟩, Subtype.ext he⟩

noncomputable def vertexEquiv [Fintype V] : S.Slot ≃ R.Index :=
  Equiv.ofBijective S.place S.place_bijective

noncomputable def edgeEquiv [Fintype V] : S.Slot ≃ R.graph.edgeSet :=
  S.vertexEquiv.trans R.edgeEquiv

theorem edge_value [Fintype V] (i : S.Chain) (k : Fin (S.length i)) :
    (S.edgeEquiv ⟨i, k⟩).val = s(S.vertex i k, S.vertex i (k.val + 1)) := by
  rw [S.step]
  rfl

theorem length_sum [Fintype V] [Fintype S.Chain] :
    ∑ i, S.length i = Fintype.card V - 1 := by
  classical
  have hc := Fintype.card_congr S.vertexEquiv
  simp only [Slot, Fintype.card_sigma, Fintype.card_fin, R.card_index] at hc
  exact hc

end Suppression

end G57
