import Cut.RootFinal

/-!
Translate the parent-indexed theorem to an equivalence from
unordered edges to the vertices with positive labels.
-/

namespace Cut.Root

open G57 List Rows

variable {V : Type*} [Fintype V] {R : Rooting V} {f : V → ℕ}

theorem Realizes.reindex (ok : Realizes R f) :
    ∃ σ : R.Index ≃ R.Index, ∀ i : R.Index, f (σ i).val = due R.parent f i.val := by
  classical
  let xs := (Finset.univ : Finset V).toList
  have pm : (xs.map (due R.parent f)).Perm (xs.map f) := ok.2.2.2
  have nd : (xs.map (due R.parent f)).Nodup :=
    pm.symm.nodup ((Finset.nodup_toList _).map ok.1)
  have mem (x : V) : x ∈ xs := by simp [xs]
  have pre (x : V) : ∃ y, f y = due R.parent f x := by
    obtain ⟨y,_,h⟩ := mem_map.mp (pm.subset (mem_map_of_mem (mem x)))
    exact ⟨y,h⟩
  choose g hg using pre
  have inj : Function.Injective g := fun x y h =>
    inj_on_of_nodup_map nd (mem x) (mem y)
      ((hg x).symm.trans ((congrArg f h).trans (hg y)))
  have fixed : g R.root = R.root :=
    ok.1 ((hg _).trans (by simp [due,R.fixed,ok.2.1]))
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,rfl⟩)
  have eq (x : V) : x ≠ R.root ↔ e x ≠ R.root := by
    change x ≠ R.root ↔ g x ≠ R.root
    rw [← fixed,inj.ne_iff,fixed]
  exact ⟨e.subtypeEquiv eq,fun i => hg i.val⟩

theorem labeling (T : SimpleGraph V) (ht : T.IsTree) (r : V) :
    ∃ f : V → ℕ, Function.Injective f ∧ f r = 0 ∧
      (∀ x, f x ≤ Λ*Fintype.card V) ∧
      ∃ e : T.edgeSet ≃ {x // x ≠ r}, ∀ x y (h : T.Adj x y),
        ((f x : ℤ)-f y).natAbs = f (e ⟨s(x,y),T.mem_edgeSet.mpr h⟩).val := by
  obtain ⟨R,rfl,rfl⟩ := Rooting.exists_graph ht r
  obtain ⟨f,ok⟩ := rooted R
  obtain ⟨σ,pay⟩ := ok.reindex
  refine ⟨f,ok.1,ok.2.1,ok.2.2.1,R.edgeEquiv.symm.trans σ,?_⟩
  intro x y h
  let z : R.graph.edgeSet := ⟨s(x,y),R.graph.mem_edgeSet.mpr h⟩
  let i := R.edgeEquiv.symm z
  have eq : s(i.val,R.parent i.val) = s(x,y) :=
    congrArg Subtype.val (R.edgeEquiv.apply_symm_apply z)
  change _ = f (σ i).val
  rw [pay,due,Nat.dist]
  rcases Sym2.eq_iff.mp eq with ⟨a,b⟩ | ⟨a,b⟩
  · rw [b,a]
    omega
  · rw [b,a]
    omega

#print axioms labeling

end Cut.Root
