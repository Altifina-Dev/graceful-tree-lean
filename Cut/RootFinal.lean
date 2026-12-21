import Cut.RootConnect

/-!
A rooted tree admits distinct labels from zero to Λ times its
order. The lengths are the positive labels, each occurring once.
-/

namespace Cut.Root

open G57 List Rows

universe u

variable {V : Type u} [Fintype V] {S : Scaffold V} {R : Rooting V}

theorem Scaffold.Valid.realize (v : S.Valid R) : ∃ f, Realizes R f := by
  obtain ⟨a,att⟩ := v.outline.attach
  have b : S.Plan R a (Fintype.card V) := ⟨v,att,att.account⟩
  obtain ⟨rs,xs,ds,d⟩ := b.prepare
  obtain ⟨sub,es,pm,asn⟩ := d.allocate v
  have starts : S.opening ⊆ keys rs :=
    fun _ hx => d.vertices.symm.subset (mem_append_left _ hx)
  have backs : ∀ w ∈ S.blocks, w.back ⊆ keys rs := by
    intro w hw z hz
    exact d.vertices.symm.subset (mem_append_right _ (mem_flatMap.mpr ⟨w,hw,hz⟩))
  obtain ⟨us,e,kv,pay⟩ := connect v.ordered d.issued starts backs d.completed asn
    (fun _ hx => sub (pm.symm.subset hx)) (fun _ hx => d.small _ (pm.symm.subset hx))
    (by have := b.small; have := d.cap; omega)
  have names : (keys (us ++ rs)).Perm S.core := by
    rw [keys_append]
    exact perm_append_comm.trans ((d.vertices.append kv).trans S.deck_core.symm)
  apply e.finish att names
  intro f hz fit
  have first := d.cost f hz (fits_append.mp fit).2
  have last := pay f fit
  apply ((names.trans S.paid_core).map _).trans
  rw [map_append,values_append]
  apply (last.append_left _).trans
  apply Perm.trans _ (first.symm.append_left _)
  rw [perm_iff_count]

  intro i
  simp only [count_append,pm.count_eq i]
  omega

theorem rooted : Principle.{u} := by
  intro V inst R
  rcases split_tree R with solved | ⟨S,h⟩
  · exact solved
  · exact h.realize

#print axioms rooted

end Cut.Root
