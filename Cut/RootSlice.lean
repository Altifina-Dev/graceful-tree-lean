import Cut.RootShape

/-!
Partition all off-core vertices between their attachments. Peeling
one level at a time gives short forests in the sibling-pair form.
-/

namespace Cut.Root.Forest

open List

variable {V : Type*} (p : V → V)

def group (f : V → Forest V) : List V → Forest V
  | [] => .empty
  | [x] => .half x (f x)
  | x :: y :: xs => .twins x y (f x) (f y) (group f xs)

theorem group_ok (f : V → Forest V) (v : V) (i : ℕ) (xs : List V)
    (h : ∀ x ∈ xs, p x = v ∧ (f x).under p x ∧ (f x).shallow i) :
    (group f xs).under p v ∧ (group f xs).shallow (i+1) ∧
    (group f xs).verts.Perm (xs.flatMap (fun x => x :: (f x).verts)) := by
  induction xs using group.induct with
  | case1 => exact ⟨trivial,trivial,Perm.refl _⟩
  | case2 x =>
    obtain ⟨a,b,c⟩ := h x mem_cons_self
    exact ⟨⟨a,b⟩,c,by simp [group,verts]⟩
  | case3 x y xs ih =>
    obtain ⟨⟨a,b,c⟩,h⟩ := forall_mem_cons.mp h
    obtain ⟨⟨e,g,k⟩,h⟩ := forall_mem_cons.mp h
    obtain ⟨u,d,perm⟩ := ih h
    refine ⟨⟨a,e,b,g,u⟩,⟨c,k,d⟩,?_⟩
    classical
    rw [perm_iff_count] at perm ⊢
    intro w
    simp only [group,verts,flatMap_cons,count_cons,count_append]
    have := perm w
    omega

variable [DecidableEq V]

noncomputable def sons (C : Finset V) (x : V) := (C.filter (fun y => p y = x)).toList

theorem mem_sons {C : Finset V} {x y : V} : y ∈ sons p C x ↔ y ∈ C ∧ p y = x := by
  simp [sons]

theorem grouped {roots : List V} (nd : roots.Nodup) {C : Finset V}
    (h : ∀ x ∈ C, p x ∈ roots) : (roots.flatMap (sons p C)).Perm C.toList := by
  have n : (roots.flatMap (sons p C)).Nodup := by
    refine nodup_flatMap.mpr ⟨fun _ _ => Finset.nodup_toList _,?_⟩
    apply nd.imp
    intro x y he
    apply disjoint_left.mpr
    intro z hz h'
    exact he ((mem_sons p |>.mp hz).2.symm.trans (mem_sons p |>.mp h').2)
  apply (perm_ext_iff_of_nodup n (Finset.nodup_toList _)).mpr
  intro x
  rw [mem_flatMap,Finset.mem_toList]
  constructor
  · rintro ⟨y,_,he⟩
    exact (mem_sons p |>.mp he).1
  · intro hx
    exact ⟨_,h x hx,(mem_sons p).mpr ⟨hx,rfl⟩⟩

theorem partition (roots : List V) (nd : roots.Nodup) (U : Finset V)
    (fr : ∀ x ∈ U, p x ∈ U ∨ p x ∈ roots)
    (b : ℕ) (low : ∀ x ∈ U, ∃ i ≤ b, p^[i] x ∉ U) :
    ∃ f : V → Forest V, (∀ x ∈ roots, (f x).under p x ∧ (f x).shallow b) ∧
      (roots.flatMap (fun x => (f x).verts)).Perm U.toList := by
  induction b generalizing roots U with
  | zero =>
    have hu : U = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨i,hi,e⟩ := low x hx
      rw [show i = 0 by omega,Function.iterate_zero_apply] at e
      exact e hx
    exact ⟨fun _ => .empty,fun _ _ => ⟨trivial,trivial⟩,by simp [verts,hu]⟩
  | succ b ih =>
    let C := U.filter (fun x => p x ∉ U)
    have mem {x} : x ∈ C ↔ x ∈ U ∧ p x ∉ U := Finset.mem_filter
    have ne {x} : x ∈ U \ C ↔ x ∈ U ∧ p x ∈ U := by
      simp only [Finset.mem_sdiff,mem]
      tauto
    have next : ∀ x ∈ U \ C, p x ∈ U \ C ∨ p x ∈ C.toList := by
      intro x hx
      rw [Finset.mem_toList,Finset.mem_sdiff]
      have := (ne.mp hx).2
      tauto
    have shallow : ∀ x ∈ U \ C, ∃ i ≤ b, p^[i] x ∉ U \ C := by
      intro x hx
      obtain ⟨i,hi,e⟩ := low x (ne.mp hx).1
      cases i with
      | zero => exact (e (ne.mp hx).1).elim
      | succ i =>
        rw [Function.iterate_succ_apply'] at e
        exact ⟨i,by omega,fun he => e (ne.mp he).2⟩
    obtain ⟨f,hf,hp⟩ := ih _ (Finset.nodup_toList _) _ next shallow
    have group_prop (x : V) := group_ok p f x b (sons p C x) (by
      intro y hy
      obtain ⟨hy,e⟩ := (mem_sons p).mp hy
      exact ⟨e,hf y (Finset.mem_toList.mpr hy)⟩)
    refine ⟨fun x => group f (sons p C x),fun x _ => ⟨(group_prop x).1,(group_prop x).2.1⟩,?_⟩
    have cp : (roots.flatMap (sons p C)).Perm C.toList :=
      grouped p nd (fun _ hx => (fr _ (mem.mp hx).1).resolve_left (mem.mp hx).2)
    refine (Perm.flatMap_left _ (fun x _ => (group_prop x).2.2)).trans ?_
    rw [← flatMap_assoc]
    have split := map_append_flatMap_perm C.toList id (fun x => (f x).verts)
    rw [map_id] at split
    refine (cp.flatMap_right _).trans (split.symm.trans ((hp.append_left _).trans ?_))
    have full : (C.toList ++ (U \ C).toList).Nodup := by
      refine nodup_append.mpr ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
      intro x hx y hy e
      subst y
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).2 (Finset.mem_toList.mp hx)
    apply (perm_ext_iff_of_nodup full (Finset.nodup_toList _)).mpr
    intro x
    simp only [mem_append,Finset.mem_toList,Finset.mem_sdiff,mem]
    tauto

#print axioms partition

end Cut.Root.Forest
