import Cut.MixCloseMiddle

/-!
Color a set in rooted order, skipping any vertices already used
to pay long lengths. The bound allows arbitrary tie breaking.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open scoped Classical
noncomputable section

variable {T : Tree}

structure Grown (B C : Board T) (X S M : ℕ) (U : Finset T.V) (cost : ℕ) : Prop where
  old : C.Extends B
  sound : C.Sound X S M
  add : C.P = B.P ∪ U
  spent : Rise B.used C.used cost

def Earlier (B : Board T) (U : Finset T.V) (k : ℕ) :=
  ∀ x ∈ U, (near T.R (B.P ∪ U.filter (fun y => T.R.depth y ≤ T.R.depth x)) x).card ≤ k

variable {B C D : Board T} {U V : Finset T.V}
  {X S M k d cap n l : ℕ} {marked : Finset Asset}

theorem Grown.refl (h : B.Sound X S M) (n : ℕ) : Grown B B X S M ∅ n :=
  ⟨.refl _,h,by simp,.refl _ _⟩

theorem Grown.trans (a : Grown B C X S M U n) (b : Grown C D X S M V l) :
    Grown B D X S M (U ∪ V) (n+l) :=
  ⟨b.old.trans a.old,b.sound,by rw [b.add,a.add,union_assoc],a.spent.trans b.spent⟩

theorem grow (h : B.Sound X S M) (m : 1 ≤ M) (narrow : 10*S ≤ M)
    (earlier : Earlier B U k) (le : k ≤ d)
    (small : (B.midSpent M marked).card + (k+1)*U.card ≤ cap)
    (many : MiddleLists M d cap marked) :
    ∃ C, Grown B C X S M U ((k+1)*U.card) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|u
    · exact ⟨_,.refl h _⟩
    obtain ⟨x,hx,maximal⟩ := U.exists_max_image T.R.depth u
    let V := U.erase x
    have sub : V ⊆ U := erase_subset ..
    have lower : Earlier B V k := by
      intro y hy
      exact (card_le_card (near_sub (union_subset_union Subset.rfl (filter_subset_filter _ sub))
        y)).trans (earlier y (sub hy))
    have cost : (k+1)*U.card = (k+1)*V.card + (k+1) := by
      rw [show U.card = V.card + 1 from (card_erase_add_one hx).symm,Nat.mul_succ]
    rw [cost] at small ⊢
    obtain ⟨C,c⟩ := ih V (erase_ssubset hx) lower (by omega)
    have add : insert x C.P = B.P ∪ U := by
      rw [c.add,← union_insert,show insert x V = U from insert_erase hx]
    by_cases hit : x ∈ C.P
    · rw [insert_eq_of_mem hit] at add
      exact ⟨C,c.old,c.sound,add,c.spent.mono (by omega)⟩
    have adj : (near T.R C.P x).card ≤ k := by
      refine le_trans (card_le_card (near_sub ?_ x)) (earlier _ hx)
      rw [c.add]
      exact union_subset_union Subset.rfl
        (fun _ hy => mem_filter.mpr ⟨sub hy,maximal _ (sub hy)⟩)
    have fit := (c.spent.middle M marked).trans (show (B.midSpent M marked).card +
      (k+1)*V.card ≤ cap by omega)
    obtain ⟨z,_,ok,rise⟩ := middle_pick c.sound m narrow hit adj le (.inl rfl) fit many
    exact ⟨_,(Board.put_extends hit z).trans c.old,ok,add,c.spent.trans rise⟩

#print axioms grow

end
end Cut.MixClose
