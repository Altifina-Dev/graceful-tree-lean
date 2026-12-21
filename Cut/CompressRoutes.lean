import Cut.CompressSpine

/-!
The chains of the suppressed tree, with their top vertices
excluded, partition the nonroot part of the site subtree.
-/

namespace Cut.Compress

open G57 List

variable {V : Type*}

theorem up_range (p : V → V) (f : ℕ → V) (step : ∀ i, p (f i) = f (i+1))
    (i n : ℕ) : Up p (f (i+n)) ((range' i n).map f) := by
  induction n generalizing i with
  | zero => simp [Up]
  | succ n ih =>
    rw [show i+n.succ = i+1+n by omega,range'_succ,map_cons,Up]
    refine ⟨?_,ih _⟩
    rw [step]
    cases n <;> simp [range'_succ]

variable {R : Rooting V} {A S : Finset V} {h : Spine R S A}

namespace Spine

noncomputable def points (D : Suppression h.rooting) (i : D.Chain) (n : ℕ) :=
  (D.vertex i n).val

noncomputable def line (D : Suppression h.rooting) (i : D.Chain) :=
  (range (D.length i)).map (points D i)

variable (D : Suppression h.rooting)

theorem line_up (i : D.Chain) :
    Up R.parent (D.reduced.parent i.val).val.val (line D i) := by
  have step (n) : R.parent (points D i n) = points D i (n+1) :=
    congrArg Subtype.val (D.step i n).symm
  simpa [range_eq_range',line,points,D.finish] using up_range R.parent _ step 0 (D.length i)

theorem mem_line {i : D.Chain} {x : V} :
    x ∈ line D i ↔ ∃ k < D.length i, (D.vertex i k).val = x := by
  simp [line,points]

theorem line_head (i : D.Chain) : ∃ xs, line D i = i.val.val.val :: xs ∧
    ∀ x ∈ xs, ∃ y : ↥A, y.val = x ∧ ¬D.keep y := by
  obtain ⟨n,len⟩ := Nat.exists_eq_succ_of_ne_zero (D.length_pos i).ne'
  rw [line,len,range_eq_range',range'_succ,map_cons]
  refine ⟨_,rfl,?_⟩
  intro x hx
  obtain ⟨k,hk,rfl⟩ := mem_map.mp hx
  obtain ⟨l,hl,e⟩ := mem_range'.mp hk
  exact ⟨D.vertex i k,rfl,D.interior i (by omega) (by omega)⟩

theorem line_nd (i : D.Chain) : (line D i).Nodup := by
  apply (nodup_map_iff_inj_on nodup_range).mpr
  intro j hj k hk he
  exact (D.vertex_unique i i (mem_range.mp hj) (mem_range.mp hk) (Subtype.ext he)).2

theorem line_nr (i : D.Chain) : R.root ∉ line D i := by
  intro hx
  obtain ⟨j,hj,he⟩ := (mem_line D).mp hx
  exact D.vertex_ne_root i hj (Subtype.ext he)

theorem line_perm [Fintype D.Chain] :
    (R.root :: Finset.univ.toList.flatMap (line D)).Perm A.toList := by
  classical
  have hn : (R.root :: Finset.univ.toList.flatMap (line D)).Nodup := by
    refine nodup_cons.mpr ⟨?_,nodup_flatMap.mpr ⟨fun i _ => line_nd D i,?_⟩⟩
    · intro hr
      obtain ⟨i,_,hi⟩ := mem_flatMap.mp hr
      exact line_nr D i hi
    · apply (Finset.nodup_toList _).imp
      intro i j ne
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨k,hk,h⟩ := (mem_line D).mp hx
      obtain ⟨l,hl,e⟩ := (mem_line D).mp hy
      exact ne (D.vertex_unique i j hk hl (Subtype.ext (h.trans e.symm))).1
  apply (perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).mpr
  intro x
  rw [mem_cons,mem_flatMap,Finset.mem_toList]
  constructor
  · rintro (rfl | ⟨i,_,hi⟩)
    · exact h.sites h.root
    obtain ⟨k,_,rfl⟩ := (mem_line D).mp hi
    exact (D.vertex i k).property
  · intro hx
    by_cases e : x = R.root
    · exact Or.inl e
    obtain ⟨i,k,hk,eq⟩ := D.vertex_exists ⟨x,hx⟩ (fun he => e (congrArg Subtype.val he))
    exact Or.inr ⟨i,by simp,(mem_line D).mpr ⟨k,hk,congrArg Subtype.val eq⟩⟩

#print axioms line_perm

end Spine
end Cut.Compress
