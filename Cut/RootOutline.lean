import Cut.RootFill

/-!
Expose the part of the tree to be labeled by the path operations.
All other vertices belong to short forests.
-/

namespace Cut.Root

open G57 List Rows

variable {V : Type*} [Fintype V] (R : Rooting V)

def short (xs : List V) (b : ℕ) :=
  ∀ x : V, ∃ i ≤ b, R.parent^[i] x = R.root ∨ R.parent^[i] x ∈ xs

structure Outline (xs : List V) : Prop where
  nd : xs.Nodup
  exclude : R.root ∉ xs
  starts : ∀ x, x ≠ R.root → R.parent x = R.root → x ∈ xs
  cover : short R xs 41

structure Attached (xs : List V) (a : V → Forest V) : Prop where
  grow : ∀ x ∈ xs, (a x).under R.parent x ∧ (a x).shallow 41
  split : (R.root :: (xs ++ xs.flatMap (fun x => (a x).verts))).Perm Finset.univ.toList

variable {R} {xs : List V} {a : V → Forest V}

theorem Attached.account (h : Attached R xs a) :
    xs.length + weight a xs + 1 = Fintype.card V := by
  simpa [weight] using h.split.length_eq

theorem Outline.attach (h : Outline R xs) : ∃ a, Attached R xs a := by
  classical
  let U := Finset.univ.filter (fun x => x ≠ R.root ∧ x ∉ xs)
  have mem {x} : x ∈ U ↔ x ≠ R.root ∧ x ∉ xs := by simp [U]
  have front (x) (hx : x ∈ U) : R.parent x ∈ U ∨ R.parent x ∈ xs := by
    obtain ⟨ne,out⟩ := mem.mp hx
    by_cases hm : R.parent x ∈ xs
    · exact Or.inr hm
    · exact Or.inl (mem.mpr ⟨fun e => out (h.starts _ ne e),hm⟩)
  have low (x) (_hx : x ∈ U) : ∃ i ≤ 41, R.parent^[i] x ∉ U := by
    obtain ⟨i,hi,e⟩ := h.cover x
    exact ⟨i,hi,by rw [mem]; tauto⟩
  obtain ⟨f,g,perm⟩ := Forest.partition _ xs h.nd U front 41 low
  refine ⟨f,g,((perm.append_left xs).cons _).trans ?_⟩
  have hn : (R.root :: (xs ++ U.toList)).Nodup := by
    apply nodup_cons.mpr
    refine ⟨by simp [mem,h.exclude],nodup_append.mpr ⟨h.nd,Finset.nodup_toList _,?_⟩⟩
    intro x hx y hy e
    subst y
    exact (mem.mp (Finset.mem_toList.mp hy)).2 hx
  apply (perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).mpr
  intro x
  simp only [mem_cons,mem_append,Finset.mem_toList,mem,Finset.mem_univ,iff_true]
  tauto

theorem Attached.finish (h : Attached R xs a) {rs extra : Rows V} (keys : (Rows.keys rs).Perm xs)
    (forest : Beneath R.parent a rs extra)
    (nd : (0 :: (values rs ++ values extra)).Nodup)
    (bound : ∀ i ∈ values rs ++ values extra, i ≤ Λ * Fintype.card V)
    (pay : ∀ f, f R.root = 0 → fits rs f →
      ((Rows.keys rs).map (due R.parent f)).Perm (values rs)) :
    ∃ f, Realizes R f := by
  apply Rows.finish R ((R.root,0) :: (rs ++ extra))
  · have eq := forest.names.trans (keys.flatMap_right _)
    change (R.root :: Rows.keys (rs ++ extra)).Perm _
    rw [keys_append]
    exact ((keys.append eq).cons _).trans h.split
  · simpa only [values,map_append,map_cons] using nd
  · exact mem_cons_self
  · rw [values,map_cons,map_append]
    exact forall_mem_cons.mpr ⟨Nat.zero_le _,bound⟩
  intro f hf
  obtain ⟨e,fh⟩ := fits_cons.mp hf
  obtain ⟨fr,fe⟩ := fits_append.mp fh
  have eq : due R.parent f R.root = 0 := by simp [due,R.fixed]
  simp only [Rows.keys,values,map_cons,map_append,eq]
  exact ((pay _ e fr).append (forest.paid _ fr fe)).cons _

#print axioms Outline.attach
#print axioms Attached.finish

end Cut.Root
