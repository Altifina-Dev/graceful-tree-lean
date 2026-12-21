import Cut.MixOpenWindowPair

/-!
Each lost mobile vertex invalidates at most one separated pair,
one spare branch and one spare leaf. The surviving pools thus
have a linear size fixed before the choice of separator.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case)
open scoped Classical
noncomputable section

variable {T : Tree} {F : Board T} {H m A B C : Finset T.V}
    {w n D d k : ℕ}

theorem filter_pool (sep : T.Separated 20 A) (few : k + (mᶜ).card ≤ A.card) :
    ∃ B ⊆ A, k ≤ B.card ∧ ∀ x ∈ B, ∀ y, T.Reach 10 x y → y ∈ m := by
  obtain ⟨B,h,sz,p⟩ := Tree.Separated.left (r := 10) sep mᶜ
  refine ⟨B,h,by omega,?_⟩
  intro x hx y d
  by_contra n
  exact p x hx y (mem_compl.mpr n) d

theorem leaf_step {x : T.V} (h : x ∈ T.leaf) :
    T.Reach 1 x (T.R.parent x) := .one ((leaf_adj h).mpr rfl)

theorem forest_pairs (off : Disjoint m F.P) (sep : T.Separated 20 A)
    (good : ∀ x ∈ A, x ∈ T.leaf ∧ T.Clear H D 20 x)
    (many : w + (mᶜ).card ≤ A.card) :
    ∃ v, PairFamily F m w (D+1) n v ∧ ∀ i, v i ∈ A := by
  obtain ⟨B,sub,sz,clear⟩ := filter_pool sep many
  obtain ⟨v,inj,mem⟩ := take_indices ((Fintype.card_fin _).le.trans sz)
  have leaf (i) := (good _ (sub (mem i))).1
  have up (i) := leaf_step (leaf i)
  have different (i j) (e : T.Reach 20 (v i) (v j)) :=
    inj (sep _ (sub (mem i)) _ (sub (mem j)) e)
  refine ⟨v,⟨leaf,?_,?_,?_,?_,by omega,?_⟩,fun i => sub (mem i)⟩
  · intro i
    exact ⟨clear _ (mem i) _ (.self _ _ _),
      clear _ (mem i) _ ((up i).extend (by decide))⟩
  · intro i j e
    have g := up i
    change T.R.parent (v i) = T.R.parent (v j) at e
    rw [e] at g
    exact different _ _ ((g.append (up j).flip).extend (by decide))
  · intro i j e
    have eq := different i j ((((up i).step (.inr e)).append (up j).flip).extend (by decide))
    exact e.ne (by rw [eq])
  · intro i
    have h := (good _ (sub (mem i))).2 _ ((up i).extend (by decide))
    exact h.2.trans (Nat.le_succ _)
  apply Limited.none
  intro i y hy e
  exact disjoint_left.mp off (clear _ (mem i) _ (((up i).step (.inr e)).extend (by decide))) hy

theorem forest_pools (off : Disjoint m F.P) (dis : Disjoint A B)
    (sep : T.Separated 20 (A ∪ B)) (sp : T.Separated 20 C)
    (far : ∀ x ∈ A ∪ B, ∀ y ∈ C, ¬ T.Reach 10 x y)
    (good : ∀ x ∈ A ∪ B, x ∈ T.leaf ∧ T.Clear H D 20 x)
    (deg : ∀ x ∈ C, T.G.degree x = d)
    (enough : w + (mᶜ).card ≤ A.card)
    (many : 4*k + (mᶜ).card ≤ B.card) (extra : 4*k + (mᶜ).card ≤ C.card) :
    ∃ u v, Template F m false w (D+1) n u ∧ Trades F m (.forest d) u k v := by
  obtain ⟨v,h,mem⟩ := forest_pairs (n := n) off (sep.sub subset_union_left)
    (fun x hx => good x (mem_union_left _ hx)) enough
  obtain ⟨X,sub,sz,safe⟩ := filter_pool sp extra
  obtain ⟨Y,low,num,free⟩ := filter_pool (sep.sub subset_union_right) many
  have separate (x) (hx : x ∈ B) (y) (hy : y ∈ C) := far x (mem_union_right _ hx) y hy
  have no (x) (hx : x ∈ X ∪ Y) (i) (p : T.Reach 10 (v i) x) : False := by
    rcases mem_union.mp hx with a|a
    · exact far _ (mem_union_left _ (mem i)) _ (sub a) p
    have same := sep _ (mem_union_left _ (mem i)) _ (mem_union_right _ (low a))
      (p.extend (by decide))
    exact disjoint_left.mp dis (mem i) (same.symm ▸ low a)
  have pick : Candidates F m (.forest d) (pair T v) X Y := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro x hx
      exact Candidate.no_contact off (safe _ hx _ (.self _ _ _))
        (fun _ e => safe _ hx _ ((Tree.Reach.one e).extend (by decide))) (deg _ (sub hx))
    · intro x hx
      exact Candidate.no_contact off (free _ hx _ (.self _ _ _))
        (fun _ e => free _ hx _ ((Tree.Reach.one e).extend (by decide)))
        (T.mem_leaf.mp (good _ (mem_union_right _ (low hx))).1)
    · apply disjoint_left.mpr
      exact fun _ a b => separate _ (low b) _ (sub a) (.self _ _ _)
    · intro x hx y hy e
      have step := Tree.Reach.one e
      rcases mem_union.mp hx with r|r <;> rcases mem_union.mp hy with t|t
      · exact e.ne (sp _ (sub r) _ (sub t) (step.extend (by decide)))
      · exact separate _ (low t) _ (sub r) (step.flip.extend (by decide))
      · exact separate _ (low r) _ (sub t) (step.extend (by decide))
      exact e.ne (sep _ (mem_union_right _ (low r)) _ (mem_union_right _ (low t))
        (step.extend (by decide)))
    intro x hx i j
    have link : T.Reach 1 (v i) (pair T v i j) := by
      unfold pair
      split
      · exact leaf_step (h.leaf i)
      exact .self _ _ _
    exact ⟨fun e => no x hx i (e.symm ▸ link.extend (by decide)),
      fun e => no x hx i ((link.step (.inr e.symm)).extend (by decide))⟩
  obtain ⟨t,ht⟩ := pick.trades sz num
  exact ⟨_,t,h.template,ht⟩

#print axioms forest_pools

end
end Cut.MixOpen
