import G57.SkeletonChains

/-! Suppression preserves degrees at all retained vertices.
The incident edges correspond by projection to their chains. -/

namespace G57

variable {V : Type*}

private def incident {I : Type*} {G : SimpleGraph V} (f : I ≃ G.edgeSet) (x : V) :
    {i : I // x ∈ (f i).val} ≃ G.incidenceSet x where
  toFun i := ⟨(f i.val).val, (f i.val).property, i.property⟩
  invFun e := ⟨f.symm ⟨e.val, e.property.1⟩, by
    rw [f.apply_symm_apply]
    exact e.property.2⟩
  left_inv i := Subtype.ext (f.symm_apply_apply i.val)
  right_inv e := by
    apply Subtype.ext
    exact congrArg (fun z : G.edgeSet => z.val) (f.apply_symm_apply ⟨e.val, e.property.1⟩)

namespace Suppression

variable {R : Rooting V} (S : Suppression R) [Fintype V]

theorem incident_iff (x : S.Kept) (i : S.Chain) (k : Fin (S.length i)) :
    x.val ∈ (S.edgeEquiv ⟨i, k⟩).val ↔
      (x = i.val ∧ k.val = 0) ∨
      (x = S.reduced.parent i.val ∧ k.val + 1 = S.length i) := by
  rw [S.edge_value, Sym2.mem_iff]
  constructor
  · rintro (he | he)
    · have hk : k.val = 0 := by
        by_contra hn
        exact S.interior i (Nat.pos_of_ne_zero hn) k.isLt (he ▸ x.property)
      rw [hk, S.start] at he
      exact Or.inl ⟨Subtype.ext he, hk⟩
    · have hk : k.val + 1 = S.length i := by
        by_contra hn
        exact S.interior i (Nat.succ_pos _) (lt_of_le_of_ne k.isLt hn) (he ▸ x.property)
      rw [hk, S.finish] at he
      exact Or.inr ⟨Subtype.ext he, hk⟩
  · rintro (⟨he, hk⟩ | ⟨he, hk⟩)
    · left
      rw [hk, S.start, he]
    · right
      rw [hk, S.finish, he]

private noncomputable def project (x : S.Kept) :
    {p : S.Slot // x.val ∈ (S.edgeEquiv p).val} →
      {i : S.Chain // x ∈ (S.reduced.edgeEquiv i).val}
  | ⟨⟨i, k⟩, h⟩ => ⟨i, by
      change x ∈ s(i.val, S.reduced.parent i.val)
      rw [Sym2.mem_iff]
      exact ((S.incident_iff x i k).mp h).imp And.left And.left⟩

private theorem project_bijective (x : S.Kept) : Function.Bijective (S.project x) := by
  constructor
  · rintro ⟨⟨i, k⟩, hk⟩ ⟨⟨j, l⟩, hl⟩ he
    have hij : i = j := congrArg Subtype.val he
    subst j
    apply Subtype.ext
    apply congrArg (Sigma.mk i)
    apply Fin.ext
    have hn := (S.reduced.adj_parent i.property).ne
    rcases (S.incident_iff x i k).mp hk with ⟨hx, h₁⟩ | ⟨hx, h₁⟩ <;>
      rcases (S.incident_iff x i l).mp hl with ⟨hy, h₂⟩ | ⟨hy, h₂⟩
    · omega
    · exact False.elim (hn (hx.symm.trans hy))
    · exact False.elim (hn (hy.symm.trans hx))
    · omega
  · rintro ⟨i, hi⟩
    have hp := S.length_pos i
    change x ∈ s(i.val, S.reduced.parent i.val) at hi
    rcases Sym2.mem_iff.mp hi with h | h
    · exact ⟨⟨⟨i, 0, hp⟩, (S.incident_iff x i _).mpr (Or.inl ⟨h, rfl⟩)⟩, rfl⟩
    · let k : Fin (S.length i) := ⟨S.length i - 1, by omega⟩
      have hk : k.val + 1 = S.length i := Nat.sub_add_cancel hp
      exact ⟨⟨⟨i, k⟩, (S.incident_iff x i k).mpr (Or.inr ⟨h, hk⟩)⟩, rfl⟩

noncomputable def incidenceEquiv (x : S.Kept) :
    R.graph.incidenceSet x.val ≃ S.reduced.graph.incidenceSet x :=
  (incident S.edgeEquiv x.val).symm.trans <|
    (Equiv.ofBijective (S.project x) (S.project_bijective x)).trans
      (incident S.reduced.edgeEquiv x)

theorem degree_eq [Fintype S.Kept] [DecidableRel S.reduced.graph.Adj]
    [DecidableRel R.graph.Adj] (x : S.Kept) :
    S.reduced.graph.degree x = R.graph.degree x.val := by
  classical
  rw [← SimpleGraph.card_incidenceSet_eq_degree, ← SimpleGraph.card_incidenceSet_eq_degree]
  exact Fintype.card_congr (S.incidenceEquiv x).symm

end Suppression

end G57
