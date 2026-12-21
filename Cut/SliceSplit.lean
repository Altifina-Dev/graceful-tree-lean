import Cut.SliceSeparate
import Cut.SliceClose

/-!
Enlarging the separating set only decreases the number of vertices
in each remaining block. We can therefore choose different sites
in different blocks after closing the separating set.
-/

namespace Cut.Slice

open G57 Finset
open scoped Classical

variable {V : Type*} [Fintype V] {R : Rooting V} {H F : Finset V}
    {L : ℕ} {f : V → V}

structure Split (R : Rooting V) (H : Finset V) (f : V → V) (L : ℕ) : Prop where
  parts : Partitioned R H f
  size : ∀ z, (piece H univ f z).card ≤ L

theorem Split.more (p : Split R H f L) (sub : H ⊆ F) : Split R F f L := by
  refine ⟨fun x y hx hy => p.parts x y (fun e => hx (sub e)) (fun e => hy (sub e)),?_⟩
  intro z
  apply le_trans _ (p.size z)
  apply card_le_card
  intro v hv
  obtain ⟨a,b,c⟩ := mem_piece.mp hv
  exact mem_piece.mpr ⟨a,fun e => b (sub e),c⟩

theorem split_tree (R : Rooting V) (L : ℕ) :
    ∃ (H : Finset V) (f : V → V), H.card*(L+1) ≤ Fintype.card V ∧ Split R H f L := by
  obtain ⟨D,g,_,b,p⟩ := separate L (show Stable R univ from fun _ _ => mem_univ _)
  rw [card_univ] at b
  refine ⟨D,g,b,?_,?_⟩
  · intro x y hx hy edge
    have a : x ∈ univ \ D := mem_sdiff.mpr ⟨mem_univ _,hx⟩
    have c : y ∈ univ \ D := mem_sdiff.mpr ⟨mem_univ _,hy⟩
    rcases (R.adj_iff.mp edge).2 with e|e
    · subst y
      exact (p.same _ a c).symm
    subst x
    exact p.same _ c a
  intro z
  apply le_trans _ (p.size z)
  apply card_le_card
  intro v hv
  obtain ⟨a,c,e⟩ := mem_piece.mp hv
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨a,c⟩,e⟩

theorem Split.many (p : Split R H f L) (S : Finset V) :
    (S \ H).card ≤ ((S \ H).image f).card * L := by
  let A := S \ H
  have sub : A ⊆ (A.image f).biUnion (piece H univ f) := by
    intro v hv
    exact mem_biUnion.mpr ⟨f v,mem_image_of_mem _ hv,
      mem_piece.mpr ⟨mem_univ _,(mem_sdiff.mp hv).2,rfl⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa only [smul_eq_mul] using
    sum_le_card_nsmul (A.image f) (fun z => (piece H univ f z).card) L (fun z _ => p.size z)

theorem Split.choose (p : Split R H f L) (S : Finset V) {m : ℕ}
    (l : 0 < L) (enough : m*L ≤ (S \ H).card) :
    ∃ B : Finset V, B ⊆ S \ H ∧ B.card = m ∧ Set.InjOn f (B : Set V) := by
  have hc := Nat.le_of_mul_le_mul_right (enough.trans (p.many S)) l
  obtain ⟨A,sub,size⟩ := exists_subset_card_eq hc
  haveI : Nonempty V := ⟨R.root⟩
  have pick (y) (hy : y ∈ A) := mem_image.mp (sub hy)
  choose! g hg eq using pick
  have inj : Set.InjOn g (A : Set V) := by
    intro u hu v hv e
    exact (eq u hu).symm.trans ((congrArg f e).trans (eq v hv))
  refine ⟨A.image g,image_subset_iff.mpr hg,(card_image_of_injOn inj).trans size,?_⟩
  intro u hu v hv e
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  exact congrArg g ((eq a ha).symm.trans (e.trans (eq b hb)))

#print axioms split_tree
#print axioms Split.choose

end Cut.Slice
