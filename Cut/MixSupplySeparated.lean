import Cut.MixSupplyPacking

/-!
Select leaf windows, spare leaves and a fixed degree of branch
before the spacing of the long paths is prescribed. Their common
degree bound extends to distance twenty.
-/

namespace Cut.MixSupply
open Filter Finset
open scoped Classical

variable {T : Family} {H : Sets T} {N x y : ℕ → ℕ}

theorem Linear.half (a : Linear N x) (b : Grows N) :
    Linear N (fun i => x i/2) := by
  apply a.of_mul 3
  exact (a.grows b 2).mono fun _ _ => by omega

theorem Linear.min (a : Linear N x) (b : Linear N y) :
    Linear N (fun i => min (x i) (y i)) := by
  rcases decide_eventually (fun i => x i ≤ y i) with h|h
  · exact a.mono (h.mono fun _ _ => by omega)
  exact b.mono (h.mono fun _ _ => by omega)

theorem split_leaves (a : Mixed T) (s : Sets T)
    (many : Linear (orders T) (fun i => (s i).card)) :
    ∃ p q : Sets T, Linear (orders T) (fun i => (p i).card) ∧
      Linear (orders T) (fun i => (q i).card) ∧
      ∀ i, p i ⊆ s i ∧ q i ⊆ s i ∧ Disjoint (p i) (q i) := by
  choose p sub size using fun i => exists_subset_card_eq
    (show (s i).card/2 ≤ (s i).card by omega)
  have half := many.half a.grows
  refine ⟨p,fun i => s i \ p i,half.mono (Eventually.of_forall fun i => (size i).ge),
    half.mono (Eventually.of_forall ?_),?_⟩
  · intro i
    rw [card_sdiff_of_subset (sub i),size]
    omega
  exact fun i => ⟨sub i,sdiff_subset,disjoint_left.mpr
    (fun _ m n => (mem_sdiff.mp n).2 m)⟩

theorem clip (a : Mixed T) (s b : Sets T)
    (leaves : Linear (orders T) (fun i => (s i).card))
    (branches : Linear (orders T) (fun i => (b i).card))
    (sep : ∀ i, (T i).Separated 20 (s i)) :
    ∃ u v : Sets T, Linear (orders T) (fun i => (u i).card) ∧
      Linear (orders T) (fun i => (v i).card) ∧
      ∀ i, u i ⊆ s i ∧ v i ⊆ b i ∧
        ∀ x ∈ u i, ∀ y ∈ v i, ¬ (T i).Reach 10 x y := by
  choose v sub size using fun i =>
    exists_subset_card_eq (min_le_left (b i).card ((s i).card/2))
  choose u inc enough apart using fun i =>
    Tree.Separated.left (r := 10) (sep i) (v i)
  have half := leaves.half a.grows
  refine ⟨u,v,half.mono (Eventually.of_forall ?_),
    (branches.min half).mono (Eventually.of_forall fun i => (size i).ge),
    fun i => ⟨inc i,sub i,apart i⟩⟩
  intro i
  have := enough i
  have := size i
  omega

theorem Sparse.clean_leaf (h : Sparse T H) (a : Mixed T) :
    ∃ (s : Sets T) (D : ℕ), Linear (orders T) (fun i => (s i).card) ∧
      ∀ i, (T i).Separated 20 (s i) ∧
        ∀ x ∈ s i, x ∈ (T i).leaf ∧ (T i).Clear (H i) D 20 x := by
  let u := fun i => (T i).freeLeaves (H i) \ H i
  have large := retain (s := fun i => (T i).freeLeaves (H i)) (r := H) h.leaf_mass h.tiny
  have zone : ∀ i, ∀ x ∈ u i, (T i).Zone (H i) x := by
    intro i x hx
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    exact ⟨n,.inr (mem_filter.mp m).2⟩
  obtain ⟨D,r,lin,clean⟩ := h.clear a u large zone 20
  obtain ⟨s,many,sep⟩ := separate (s := r) (H := H) (r := 20) (D := D) lin
    (fun i x hx => (clean i x hx).2)
  refine ⟨s,D,many,fun i => ⟨(sep i).2,?_⟩⟩
  intro x hx
  obtain ⟨m,b⟩ := clean i x ((sep i).1 hx)
  exact ⟨(mem_filter.mp (mem_sdiff.mp m).1).1,b⟩

theorem Sparse.clean_branch (h : Sparse T H) (a : Mixed T) :
    ∃ (s : Sets T) (D d : ℕ), 3 ≤ d ∧ Linear (orders T) (fun i => (s i).card) ∧
      ∀ i, (T i).Separated 20 (s i) ∧
        ∀ x ∈ s i, (T i).G.degree x = d ∧ (T i).Clear (H i) D 20 x := by
  let u := fun i => (T i).branches (H i)
  have zone : ∀ i, ∀ x ∈ u i, (T i).Zone (H i) x := by
    intro i x hx
    obtain ⟨m,n,_⟩ := (T i).mem_branches.mp hx
    exact ⟨n,.inl m⟩
  obtain ⟨D,r,lin,clean⟩ := h.clear a u h.branches zone 20
  obtain ⟨s,many,sep⟩ := separate (s := r) (H := H) (r := 20) (D := D) lin
    (fun i x hx => (clean i x hx).2)
  obtain ⟨d,code⟩ := finite_choice s many
    (fun i x (d : Fin (D+1)) => (T i).G.degree x = d.val)
    (fun i x hx => ⟨⟨_,Nat.lt_succ_of_le (clean i x ((sep i).1 hx)).2.here.2⟩,rfl⟩)
  let v (i : ℕ) := (s i).filter (fun x => (T i).G.degree x = d.val)
  have good : Linear (orders T) (fun i => (v i).card) := by
    convert code using 1
    funext i
    unfold v
    congr 2
  refine ⟨v,D,d.val,?_,good,fun i => ⟨(sep i).2.sub (filter_subset _ _),?_⟩⟩
  · obtain ⟨j,hj⟩ := (good.grows a.grows 1).exists
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (v j).card from hj)
    obtain ⟨m,e⟩ := mem_filter.mp hx
    rw [← e]
    exact ((T j).mem_branches.mp (clean j _ ((sep j).1 m)).1).2.2
  intro x hx
  obtain ⟨m,e⟩ := mem_filter.mp hx
  exact ⟨e,(clean i _ ((sep i).1 m)).2⟩

#print axioms clip
#print axioms Sparse.clean_branch
#print axioms Sparse.clean_leaf

end Cut.MixSupply
