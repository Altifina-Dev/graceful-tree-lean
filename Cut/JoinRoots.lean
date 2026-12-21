import Cut.JoinPieces

/-!
Rooting the two skeletons at the attachments of the selected connection.
Both retain their other long chains as edges for the grid construction.
-/

namespace Cut.Join

open G57

variable {m q : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {side color : Principal m → Bool} {cut : Fin m}

theorem shape_root (hr : p.Rooted) :
    ∃ R : Rooting (Principal m), R.root = none ∧ ∀ i, R.parent (some i) = p i := by
  obtain ⟨d,h⟩ := hr
  let e := fun x : Principal m => x.elim 0 (fun i => d i + 1)
  have he (i) : e (p i) < e (some i) := by
    cases hp : p i with
    | none => exact Nat.succ_pos _
    | some j => exact Nat.succ_lt_succ (h i j hp)
  refine ⟨⟨none,fun x => x.elim none p,e,rfl,?_⟩,rfl,fun _ => rfl⟩
  rintro (_|i) hn
  · contradiction
  · exact he i

structure PairRoots (p : SkeletonShape m) (cut : Fin m) (side : Principal m → Bool)
    (parent : Principal m → Principal m) (height : Principal m → ℕ) : Prop where
  roots : ∀ x, parent x = x ↔ x = some cut ∨ x = p cut
  fall : ∀ x, parent x ≠ x → height (parent x) < height x
  same : ∀ x, side (parent x) = side x
  edge : ∀ i, i ≠ cut → some i ≠ p i ∧ (parent (some i) = p i ∨ parent (p i) = some i)

theorem Division.same {i : Fin m} (d : Division L p q side color cut) (hne : i ≠ cut) :
    side (some i) = side (p i) := by
  by_cases he : L.len i < q
  · exact d.short i he
  · obtain ⟨hs,ht⟩ := d.others i hne (by omega)
    rw [hs,ht]

theorem Division.rooted (d : Division L p q side color cut) (hr : p.Rooted) :
    ∃ parent height, PairRoots p cut side parent height := by
  obtain ⟨R,r,h⟩ := shape_root hr
  obtain ⟨S,root,graph⟩ := Rooting.exists_graph R.isTree (some cut)
  have fix : S.parent (some cut) = some cut := root ▸ S.fixed
  have adj (i) : S.graph.Adj (some i) (p i) := by
    rw [graph,← h i]
    exact R.adj_parent (by simp [r])
  have cutEdge : S.parent (p cut) = some cut := by
    obtain ⟨hne,hd⟩ := S.adj_iff.mp (adj cut)
    exact hd.resolve_left (by rw [fix]; exact hne)
  let parent := fun x => if x = p cut then x else S.parent x
  have tf (x) (hx : x ≠ some cut) (hp : x ≠ p cut) :
      side (S.parent x) = side x := by
    have ne : x ≠ S.root := root.symm ▸ hx
    have he := S.adj_parent ne
    rw [graph] at he
    obtain ⟨neq,hxy⟩ := R.adj_iff.mp he
    rcases hxy with hxy | hxy
    · cases x with
      | none => rw [← r,R.fixed,r] at hxy; exact (neq hxy).elim
      | some i =>
        rw [← hxy,h i]
        exact (d.same (by rintro rfl; contradiction)).symm
    · cases hy : S.parent x with
      | none =>
        rw [hy,← r,R.fixed] at hxy
        exact (neq (hxy.symm.trans (r.trans hy.symm))).elim
      | some i =>
        rw [hy,h i] at hxy
        have hn : i ≠ cut := by rintro rfl; exact hp hxy.symm
        exact (d.same hn).trans (congrArg side hxy)
  refine ⟨parent,S.depth,?_,?_,?_,?_⟩
  · intro x
    unfold parent
    split
    · simp_all only [or_true]
    · rename_i hn
      constructor
      · intro he
        by_cases hx : x = S.root
        · exact Or.inl (hx.trans root)
        · exact ((S.fall x hx).ne (congrArg S.depth he)).elim
      · rintro (rfl | hp)
        · exact fix
        · contradiction
  · intro x hx
    unfold parent at hx ⊢
    split at hx
    · contradiction
    · rename_i hn
      rw [if_neg hn]
      exact S.fall x (by rintro rfl; exact hx S.fixed)
  · intro x
    unfold parent
    split
    · rfl
    · rename_i hp
      by_cases hx : x = some cut
      · rw [hx,fix]
      · exact tf x hx hp
  · intro i hi
    obtain ⟨hne,he⟩ := S.adj_iff.mp (adj i)
    refine ⟨hne,?_⟩
    have hs := d.same hi
    rcases he with he | he
    · left
      apply Eq.trans _ he
      apply if_neg
      intro hx
      rw [hx,cutEdge] at he
      rw [hx,← he] at hs
      exact d.separated hs.symm
    · right
      apply Eq.trans _ he
      apply if_neg
      intro hx
      rw [hx,cutEdge] at he
      exact hi (Option.some.inj he.symm)

#print axioms Division.rooted

end Cut.Join
