import Cut.SiteReady

/-!
Numerical requests indexed by their parents. They can be freely
reordered, first on the compressed tree and then on the original.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset List
open scoped Classical

variable {V : Type*}

noncomputable def copies (S : Finset V) (t : V → ℕ) :=
  S.toList.flatMap (fun x => replicate (t x) x)

theorem copies_count [DecidableEq V] (S : Finset V) (t : V → ℕ) (x : V) :
    (copies S t).count x = if x ∈ S then t x else 0 := by
  simp only [copies,count_flatMap,Function.comp_def,count_replicate,beq_iff_eq,
    sum_map_toList,sum_ite_eq']

theorem copies_length (S : Finset V) (t : V → ℕ) :
    (copies S t).length = ∑ v ∈ S, t v := by
  simp only [copies,length_flatMap,length_replicate,sum_map_toList]

theorem copies_restrict {S U : Finset V} (t : V → ℕ) (sub : S ⊆ U) :
    ((copies (S.subtype (· ∈ U)) (fun v => t v.val)).map Subtype.val).Perm (copies S t) := by
  let B := S.subtype (· ∈ U)
  have f : (B.toList.map Subtype.val).Perm S.toList := by
    apply (perm_ext_iff_of_nodup ((nodup_toList B).map
      (@Subtype.val_injective V (· ∈ U))) (nodup_toList _)).mpr
    intro x
    simp only [List.mem_map,mem_toList,B,mem_subtype]
    constructor
    · rintro ⟨z,h,rfl⟩
      exact h
    intro h
    exact ⟨⟨x,sub h⟩,h,rfl⟩
  simpa only [copies,B,map_flatMap,map_replicate,flatMap_map,Function.comp_def] using
    f.flatMap_right (fun x => replicate (t x) x)

variable [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {R : Rooting V} {U : Finset V}

theorem Prune.parents (b : Prune T R U) {S : Finset U}
    (outside : ∀ z : U, z ∉ S → demand T U z.val = 0) :
    ((removed U).map b.up).Perm (copies S (fun z => demand T U z.val)) := by
  letI : BEq U := instBEqOfDecidableEq
  let f : U → ℕ := fun z => (Fintype.equivFin U z).val
  have inj : Function.Injective f := Fin.val_injective.comp (Fintype.equivFin U).injective
  apply perm_iff_count.mpr
  intro z
  refine Eq.trans ?_ (copies_count S (fun z => demand T U z.val) z).symm
  refine Eq.trans (count_map_of_injective _ f inj z).symm ?_
  rw [List.map_map]
  have e : ((removed U).map (f ∘ b.up)).count (f z) = demand T U z.val :=
    b.asks_count inj z
  rw [e]
  split
  · rfl
  next h => exact outside _ h

end Cut.Piles
