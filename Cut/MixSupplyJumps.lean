import Cut.MixSupplyStraight

/-!
For any linear set of branches, a linear subset has another branch
a bounded number of steps towards the root. The image is linear as
well, so this statement can be iterated.
-/

namespace Cut.MixSupply
open Filter Finset
open scoped Classical

variable {T : Family} {H : Sets T}

theorem jumps (a : Mixed T) (s : Sets T) (many : Linear (orders T) (fun i => (s i).card))
    (branch : ∀ i, ∀ x ∈ s i, 3 ≤ (T i).G.degree x) :
    ∃ D : ℕ, Linear (orders T) (fun i => ((s i).filter ((T i).Jump D)).card) := by
  apply fixed_cut
  intro f g
  let w (i : ℕ) := (s i).filter fun x => ¬(T i).Jump (f i) x
  have lost : Tiny (orders T) (fun i => (w i).card) :=
    disjoint_loss a g (fun i => (T i).straight_bound _ _ (branch i))
  refine many.keep lost (Eventually.of_forall ?_)
  intro i
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  by_cases e : (T i).Jump (f i) x
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,e⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hx,e⟩)

abbrev Maps (T : Family) := ∀ i, (T i).V → (T i).V

theorem Sparse.advance (h : Sparse T H) (a : Mixed T) (s : Sets T)
    (many : Linear (orders T) (fun i => (s i).card))
    (sub : ∀ i, s i ⊆ (T i).branches (H i)) :
    ∃ (D : ℕ) (u : Sets T) (f : Maps T),
      Linear (orders T) (fun i => ((u i).image (f i)).card) ∧
      ∀ i, u i ⊆ s i ∧ (u i).image (f i) ⊆ (T i).branches (H i) ∧
        ∀ x ∈ u i, ∃ d : ℕ, 0 < d ∧ d ≤ D ∧ (T i).up x d = f i x := by
  obtain ⟨D,lin⟩ := jumps a s many (fun i x hx =>
    ((T i).mem_branches.mp (sub i hx)).2.2)
  let r (i : ℕ) := (s i).filter ((T i).Jump D)
  have zone : ∀ i, ∀ x ∈ r i, (T i).Zone (H i) x := by
    intro i x hx
    obtain ⟨b,n,_⟩ := (T i).mem_branches.mp (sub i (mem_filter.mp hx).1)
    exact ⟨n,.inl b⟩
  obtain ⟨M,u,large,clear⟩ := h.clear a r lin zone (D+D)
  have exists_step (i : ℕ) (x : (T i).V) (hx : x ∈ u i) :
      ∃ d, 0 < d ∧ d ≤ D ∧ 3 ≤ (T i).G.degree ((T i).up x d) := by
    obtain ⟨m,c⟩ := clear i x hx
    obtain ⟨d,pos,le,e⟩ := (mem_filter.mp m).2
    have off := (c _ (((T i).up_reach x d).extend (by omega))).1
    exact ⟨d,pos,le,e.resolve_left (fun eq => off (eq.symm ▸ h.root i))⟩
  choose! d pos bound deg using exists_step
  let f (i : ℕ) (x : (T i).V) := (T i).up x (d i x)
  have short (i : ℕ) (x : (T i).V) (hx : x ∈ u i) :
      (T i).Reach D x (f i x) := ((T i).up_reach x _).extend (bound i x hx)
  have clean (i : ℕ) (x : (T i).V) (hx : x ∈ u i) :
      (T i).Clear (H i) M D (f i x) := (clear i x hx).2.near (short i x hx) le_rfl
  refine ⟨D,u,f,?_,?_⟩
  · apply large.of_mul ((M+1)^D)
    refine Eventually.of_forall ?_
    intro i
    have cover : u i ⊆ ((u i).image (f i)).biUnion ((T i).ball D) := by
      intro x hx
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hx,Tree.mem_ball.mpr (short i x hx).flip⟩
    apply (card_le_card cover).trans
    rw [mul_comm]
    apply card_biUnion_le_card_mul
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact Tree.ball_bound (clean i x hx)
  intro i
  refine ⟨fun x hx => (mem_filter.mp (clear i x hx).1).1,?_,
    fun x hx => ⟨_,pos i x hx,bound i x hx,rfl⟩⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have b : 3 ≤ (T i).G.degree (f i x) := deg i x hx
  exact (T i).mem_branches.mpr ⟨(T i).mem_core.mpr (by omega),(clean i x hx).here.1,b⟩

#print axioms Sparse.advance

end Cut.MixSupply
