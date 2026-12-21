import Cut.CompressClip

/-!
Partition all vertices outside the site subtree among their first
ancestors in it. The paired forest partition also applies at
arbitrary height, before any labels have been assigned.
-/

namespace Cut.Compress

open G57 List

variable {V : Type*} {R : Rooting V} {A S : Finset V}

theorem to_root (R : Rooting V) (x : V) :
    ∃ i ≤ R.depth x, R.parent^[i] x = R.root := by
  induction x using WellFounded.induction (measure R.depth).wf with
  | h x ih =>
    by_cases e : x = R.root
    · exact ⟨0,Nat.zero_le _,e⟩
    have d := R.fall x e
    obtain ⟨i,hi,h⟩ := ih _ d
    exact ⟨i+1,by omega,h⟩

theorem Spine.forests [Fintype V] (h : Spine R S A) :
    ∃ off : V → List V, (∀ x ∈ A, Below R x (off x)) ∧
      (A.toList ++ A.toList.flatMap off).Perm Finset.univ.toList := by
  classical
  let U := Finset.univ \ A
  have mem (x : V) : x ∈ U ↔ x ∉ A := by simp [U]
  let b := ∑ x, R.depth x
  have low (x : V) (_hx : x ∈ U) : ∃ i ≤ b, R.parent^[i] x ∉ U := by
    obtain ⟨i,hi,e⟩ := to_root R x
    have le : R.depth x ≤ b :=
      Finset.single_le_sum (f := R.depth) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    exact ⟨i,hi.trans le,by rw [e,mem]; exact not_not.mpr (h.sites h.root)⟩

  obtain ⟨f,g,pm⟩ := Root.Forest.partition R.parent A.toList A.nodup_toList U
    (fun _ _ => by rw [mem,Finset.mem_toList]; tauto) b low
  have work (x : V) : ∃ ys : List V, x ∈ A → ys.Perm (f x).verts ∧ Below R x ys := by
    by_cases hx : x ∈ A
    · obtain ⟨ys,p,e⟩ := Below.flatten (f x) (g x (Finset.mem_toList.mpr hx)).1
      exact ⟨ys,fun _ => ⟨p,e⟩⟩
    · exact ⟨[],fun hx' => (hx hx').elim⟩
  choose off ho using work
  have split : (A.toList.flatMap off).Perm U.toList :=
    (Perm.flatMap_left _ (fun x hx => (ho x (Finset.mem_toList.mp hx)).1)).trans pm
  refine ⟨off,fun x hx => (ho x hx).2,(split.append_left _).trans ?_⟩
  have nd : (A.toList ++ U.toList).Nodup := by
    refine nodup_append.mpr ⟨A.nodup_toList,U.nodup_toList,?_⟩
    rintro x hx y hy rfl
    exact (mem x).mp (Finset.mem_toList.mp hy) (Finset.mem_toList.mp hx)
  apply (perm_ext_iff_of_nodup nd (Finset.nodup_toList _)).mpr
  intro x
  simp [mem]
  exact Classical.em _

#print axioms Spine.forests

end Cut.Compress
