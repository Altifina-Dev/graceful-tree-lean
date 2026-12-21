import Cut.MixSupplyJumps

/-!
Repeated bounded jumps give many starts with a prescribed number
of branch vertices at positive ancestor distances.
-/

namespace Cut.MixSupply
open Filter Finset
open scoped Classical

def Tree.Upstream (T : Tree) (b D : ℕ) (x : T.V) :=
  ∃ J : Finset ℕ, b ≤ J.card ∧
    ∀ j ∈ J, 0 < j ∧ j ≤ D ∧ 3 ≤ T.G.degree (T.up x j)

theorem Tree.Upstream.step {T : Tree} {b D E d : ℕ} {x y : T.V}
    (p : T.Upstream b E y) (branch : 3 ≤ T.G.degree y)
    (pos : 0 < d) (le : d ≤ D) (e : T.up x d = y) :
    T.Upstream (b+1) (D+E) x := by
  obtain ⟨J,count,good⟩ := p
  let f := fun j : ℕ => d+j
  have fresh : d ∉ J.image f := by
    intro hit
    obtain ⟨j,hj,eq⟩ := mem_image.mp hit
    have := (good j hj).1
    unfold f at eq
    omega
  refine ⟨insert d (J.image f),?_,?_⟩
  · rw [card_insert_of_notMem fresh,card_image_of_injective _ (show Function.Injective f from fun _ _ h => Nat.add_left_cancel h)]
    omega
  intro j hj
  rcases mem_insert.mp hj with rfl|m
  · exact ⟨pos,by omega,e.symm ▸ branch⟩
  obtain ⟨k,hk,rfl⟩ := mem_image.mp m
  obtain ⟨lo,hi,a⟩ := good k hk
  unfold f
  rw [← T.up_add,e]
  exact ⟨by omega,by omega,a⟩

theorem Sparse.upstream {T : Family} {H : Sets T} (h : Sparse T H) (a : Mixed T)
    (b : ℕ) (s : Sets T) (many : Linear (orders T) (fun i => (s i).card))
    (sub : ∀ i, s i ⊆ (T i).branches (H i)) :
    ∃ (D : ℕ) (u : Sets T), Linear (orders T) (fun i => (u i).card) ∧
      ∀ i, ∀ x ∈ u i, x ∈ s i ∧ (T i).Upstream b D x := by
  induction b generalizing s with
  | zero =>
    exact ⟨0,s,many,fun _ _ m => ⟨m,∅,Nat.zero_le _,by simp⟩⟩
  | succ b ih =>
    obtain ⟨D,v,f,linear,ok⟩ := h.advance a s many sub
    obtain ⟨E,w,large,rich⟩ := ih (fun i => (v i).image (f i)) linear
      (fun i => (ok i).2.1)
    let u (i : ℕ) := (v i).filter (fun x => f i x ∈ w i)
    refine ⟨D+E,u,large.mono (Eventually.of_forall ?_),?_⟩
    · intro i
      have reach : w i ⊆ (u i).image (f i) := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_image.mp (rich i y hy).1
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
      exact (card_le_card reach).trans card_image_le
    intro i x hx
    obtain ⟨mem,hit⟩ := mem_filter.mp hx
    obtain ⟨d,pos,le,e⟩ := (ok i).2.2 x mem
    have branch := (T i).mem_branches.mp ((ok i).2.1 (mem_image_of_mem _ mem))
    exact ⟨(ok i).1 mem,(rich i _ hit).2.step branch.2.2 pos le e⟩

#print axioms Sparse.upstream

end Cut.MixSupply
