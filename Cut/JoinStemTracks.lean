import Cut.JoinStemBounds

/-!
The two tips of an exceptional edge may be close. Put them into
different lists and keep every other pair separated.
-/

namespace Cut.Join.Grid

open List

variable {g : ℕ} {xs ys : List ℕ}

theorem gap_ne (hg : 0 < g) {x y : ℕ} (h : separated g x y) : x ≠ y := by
  unfold separated at h
  omega

theorem sub_nodup (h : xs.Subperm ys) (n : ys.Nodup) : xs.Nodup := by
  obtain ⟨_,eq,sub⟩ := h
  exact eq.nodup (n.sublist sub)

theorem sub_gaps (h : xs.Subperm ys) (sep : ys.Pairwise (separated g)) :
    xs.Pairwise (separated g) := by
  obtain ⟨_,eq,sub⟩ := h
  exact (eq.pairwise_iff (fun a => a.symm)).mp (sep.sublist sub)

structure Tracks (g : ℕ) (xs : List ℕ) : Prop where
  nd : xs.Nodup
  pair : ∃ A B : List ℕ, (A++B).Perm xs ∧ A.Pairwise (separated g) ∧ B.Pairwise (separated g)

namespace Tracks

theorem single (hg : 0 < g) (h : xs.Pairwise (separated g)) : Tracks g xs :=
  ⟨h.imp (gap_ne hg),xs,[],Perm.of_eq (append_nil xs),h,by simp⟩

theorem subset (h : Tracks g ys) (sub : xs.Subperm ys) : Tracks g xs := by
  obtain ⟨A,B,e,u,v⟩ := h.pair
  obtain ⟨_,eq,ss⟩ := sub.trans e.symm.subperm
  obtain ⟨a,b,rfl,ha,hb⟩ := sublist_append_iff.mp ss
  exact ⟨sub_nodup sub h.nd,a,b,eq,u.sublist ha,v.sublist hb⟩

theorem append (h : Tracks g xs) (i : Tracks g ys) (hg : 0 < g)
    (sep : ∀ x ∈ xs, ∀ y ∈ ys, separated g x y) : Tracks g (xs ++ ys) := by
  obtain ⟨A,B,e,u,v⟩ := h.pair
  obtain ⟨C,D,f,w,z⟩ := i.pair
  have eq : ((A++C)++(B++D)).Perm ((A++B)++(C++D)) := by
    rw [perm_iff_count]
    intro x
    simp only [count_append]
    omega
  refine ⟨nodup_append.mpr ⟨h.nd,i.nd,fun x hx y hy => gap_ne hg (sep x hx y hy)⟩,
    A++C,B++D,eq.trans (e.append f),pairwise_append.mpr ⟨u,w,?_⟩,pairwise_append.mpr ⟨v,z,?_⟩⟩
  · exact fun _ hx _ hy => sep _ (e.subset (mem_append_left _ hx))
      _ (f.subset (mem_append_left _ hy))
  · exact fun _ hx _ hy => sep _ (e.subset (mem_append_right _ hx))
      _ (f.subset (mem_append_right _ hy))

theorem tips_pair {es : List Exception} {base : ℕ} (hg : 0 < g)
    (pos : ∀ e ∈ es, 1 ≤ e.2)
    (sep : es.Pairwise (fun e f => far base g e (tips base f))) :
    Tracks g (es.flatMap (tips base)) := by
  induction es with
  | nil => exact single hg (by simp)
  | cons e es ih =>
    obtain ⟨he,h⟩ := forall_mem_cons.mp pos
    obtain ⟨h₁,h₂⟩ := pairwise_cons.mp sep
    have one : Tracks g (tips base e) := by
      exact ⟨by simp [tips]; omega,[base+e.1],[base+e.1+e.2],Perm.refl _,by simp,by simp⟩
    rw [flatMap_cons]
    apply one.append (ih h h₂) hg
    intro x hx y hy
    obtain ⟨f,hf,hy⟩ := mem_flatMap.mp hy
    exact h₁ f hf x hx y hy

end Tracks

theorem Run.Positioned.tracks {ι : Type*} {A : Finset ι} {f : ι → Run} {r : Ranks ι}
    {u : Bool → List ℕ} (p : Positioned A f u g r) (hg : 0 < g) (ht : Tracks g (u false)) :
    Tracks g (updated A f u r false) := by
  apply ht.append _ hg
  · intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    exact (p.clear _ (Finset.mem_toList.mp hz) x hx).symm
  · apply Tracks.single hg
    apply pairwise_map.mpr
    exact (Finset.nodup_toList _).pairwise_of_forall_ne (fun _ hx _ hy =>
      p.distinct _ (Finset.mem_toList.mp hx) _ (Finset.mem_toList.mp hy))

#print axioms Tracks.tips_pair
#print axioms Run.Positioned.tracks

end Cut.Join.Grid
