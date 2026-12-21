import Cut.MixOpenPriority

/-!
Run the separator only on a stable set F containing all hubs.
The omitted parts have bounded order, and all their attachments
to F lie at hubs. They may therefore keep their own block tags.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

structure Protected (T : Tree) (U F : Finset T.V) (K : ℕ) : Prop where
  hubs : U ⊆ F
  stable : Stable T.R F
  boundary : ∀ v, v ∉ F → T.R.parent v ∈ F → T.R.parent v ∈ U
  parts : ∃ f, Blocks T.R Fᶜ K f
  small : ∀ v, v ∉ F → T.G.degree v ≤ K

variable {T : Tree} {U F H J : Finset T.V} {K : ℕ}

theorem stable_closed (a : Stable T.R F) : Closed T.R F := by
  intro x no
  have sub : near T.R F x ⊆ {T.R.parent x} := by
    intro y hy
    obtain ⟨m,e⟩ := mem_near.mp hy
    apply mem_singleton.mpr
    exact ((T.R.adj_iff.mp e).2.resolve_right (fun eq => no (eq ▸ a y m))).symm
  exact (card_le_card sub).trans (card_singleton _).le

theorem unprotected (T : Tree) (U : Finset T.V) (K : ℕ) : Protected T U univ K :=
  ⟨subset_univ _,fun _ _ => mem_univ _,fun v no => (no (mem_univ v)).elim,
    trivial_blocks _ (by simp),fun v no => (no (mem_univ v)).elim⟩

theorem Protected.merge (a : Protected T U F K) (cover : U ⊆ H)
    (cut : J ⊆ H) {g : T.V → T.V} (b : Blocks T.R (F \ J) K g) :
    ∃ f, Split T.R H f K := by
  obtain ⟨p,parts⟩ := a.parts
  let f (x) := if x ∈ F then g x else p x
  have allowed (x : T.V) (hx : x ∈ F) (no : x ∉ H) : x ∈ F \ J :=
    mem_sdiff.mpr ⟨hx,fun e => no (cut e)⟩
  have same (x : T.V) (hx : x ∉ H) (hy : T.R.parent x ∉ H) :
      f (T.R.parent x) = f x := by
    by_cases h : x ∈ F
    · have hp := a.stable x h
      rw [show f x = g x from if_pos h,show f (T.R.parent x) = g _ from if_pos hp]
      exact b.same _ (allowed _ h hx) (allowed _ hp hy)
    have hp : T.R.parent x ∉ F := fun e => hy (cover (a.boundary x h e))
    rw [show f x = p x from if_neg h,show f (T.R.parent x) = p _ from if_neg hp]
    exact parts.same _ (mem_compl.mpr h) (mem_compl.mpr hp)
  refine ⟨f,?_,?_⟩
  · intro x y hx hy e
    rcases (T.R.adj_iff.mp e).2 with r|r
    · subst y
      exact (same x hx hy).symm
    subst x
    exact same y hy hx
  intro z
  by_cases hz : z ∈ F
  · apply le_trans _ (b.size z)
    apply card_le_card
    intro x h
    obtain ⟨_,no,e⟩ := mem_piece.mp h
    by_cases m : x ∈ F
    · exact mem_filter.mpr ⟨allowed _ m no,(show g x = f x from (if_pos m).symm).trans e⟩
    have r : p x = z := (show f x = p x from if_neg m).symm.trans e
    exact (mem_compl.mp (parts.inside x (mem_compl.mpr m)) (r.symm ▸ hz)).elim
  apply le_trans _ (parts.size z)
  apply card_le_card
  intro x h
  obtain ⟨_,no,e⟩ := mem_piece.mp h
  by_cases m : x ∈ F
  · have r : g x = z := (show f x = g x from if_pos m).symm.trans e
    exact (hz (r ▸ (mem_sdiff.mp (b.inside x (allowed _ m no))).1)).elim
  exact mem_filter.mpr ⟨mem_compl.mpr m,(show f x = p x from if_neg m).symm.trans e⟩

theorem Protected.cut (a : Protected T U F K) :
    ∃ B : Finset T.V, B ⊆ F ∧ K*B.card ≤ 3*T.size ∧
      ∀ H, U ⊆ H → B ⊆ H → (∀ v, v ∉ H → T.G.degree v ≤ K) ∧ ∃ f, Split T.R H f K := by
  obtain ⟨J,g,sub,count,b⟩ := separate K a.stable
  have high : T.high K ⊆ F := by
    intro x h
    by_contra no
    exact (T.mem_high.mp h).not_ge (a.small x no)
  refine ⟨J ∪ T.high K,union_subset sub high,?_,?_⟩
  · have low : K*J.card ≤ T.size := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left _ (Nat.le_succ K)).trans (count.trans (card_le_univ _))
    apply (Nat.mul_le_mul_left K (card_union_le _ _)).trans
    rw [Nat.mul_add]
    have := T.high_count K
    omega
  intro H cover all
  refine ⟨?_,a.merge cover (subset_union_left.trans all) b⟩
  intro v no
  exact le_of_not_gt fun h => no (all (mem_union_right _ (T.mem_high.mpr h)))

#print axioms Protected.cut

end Cut.MixOpen
