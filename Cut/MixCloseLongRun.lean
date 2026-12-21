import Cut.MixCloseProgress

/-!
Run from the end of the opening to the first short length. The
budget and the threshold for each list refer to the initial board.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree} {B C : Board T} {A : ℕ → Finset T.V} {path : Bool} {W : Finset (Window T)}
  {X S M r : ℕ} {marked : Finset Asset}

theorem Begun.progress (a : Begun B C M S r A marked) (p : Pending B path W)
    (clear : Disjoint (allOffers S A) (holes path W)) :
    Progress B C path W W M S r A marked := by
  refine ⟨a.old,a.exact,union_subset_union a.old.1 Subset.rfl,
    a.offers.trans (union_subset_union subset_union_left Subset.rfl),?_,Subset.rfl,
    Nat.le_add_right _ _,a.spent.mono (by omega),fun _ => a.middle⟩
  apply p.grow a.old.1
  exact Disjoint.mono_right a.offers (disjoint_union_right.mpr ⟨p.free,clear.symm⟩)

theorem long_run (h : B.Sound X S M) (p : Pending B path W)
    (c : C.Sound X S M) (a : Begun B C M S r A marked)
    (clear : Disjoint (allOffers S A) (holes path W))
    (cut : 20 ≤ r) (stop : r ≤ limit M)
    (legal : Legal path M marked.toList) (marks : anchors B path W ⊆ marked)
    (many : LongLists B path W M r marked)
    (enough : path = true → missed B M (limit M) < W.card) :
    ∃ D F, D.Sound X S M ∧ Progress B D path W F M S (limit M) A marked := by
  suffices ∀ j, r ≤ j → j ≤ limit M →
      ∃ D F, D.Sound X S M ∧ Progress B D path W F M S j A marked from
    this _ stop le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ => ⟨_,_,c,a.progress p clear⟩
  | succ j hj ih =>
    intro top
    obtain ⟨D,F,d,g⟩ := ih (by omega)
    by_cases hit : (M:ℤ)-j ∈ D.paid
    · exact ⟨_,_,d,g.skip hit⟩
    have active : path = true → F.Nonempty := by
      intro hp
      have := (missed_mono B M (show j ≤ limit M by omega)).trans_lt (enough hp)
      have := g.lost
      exact card_pos.mp (by omega)
    have room (i) (m : i ∈ longCases path M) (eq : i.1 = j) :
        2*(blocked D path F M j marked).card < (Success path M i marked).card := by
      have key := many i m (eq.symm ▸ hj)
      rw [eq] at key
      exact (Nat.mul_le_mul_left _ (g.bound p h d)).trans_lt key
    obtain ⟨w,hw,E,s⟩ := long_select d g.pending legal ((p.anchors_sub g.old g.sub).trans marks)
      active (cut.trans hj) (by omega) room hit
    exact ⟨_,_,s.sound,g.step hw s hit⟩

#print axioms long_run

end
end Cut.MixClose
