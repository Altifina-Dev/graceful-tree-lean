import Cut.CompressRoutes

/-!
Compress the site subtree. The retained lists have one record
per retained vertex, including one record for the root.
-/

namespace Cut.Compress

open G57 List

variable {V : Type*} {R : Rooting V} {A S B : Finset V}

structure Base (R : Rooting V) (A B : Finset V) (ls : List (Link V)) : Prop where
  cover : (ls.flatMap Link.route).Perm A.toList
  keep : ∀ x ∈ B, x ∈ ls.map Link.bot
  closed : Closed ls
  safe : ∀ l ∈ ls, l.Safe R.parent B

theorem flatMap_length {α β : Type*} (xs : List α) (f : α → List β) {c : ℕ}
    (h : ∀ i, (f i).length ≤ c) : (xs.flatMap f).length ≤ c*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [flatMap_cons,length_append,length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih (h _)

namespace Spine

theorem compress (h : Spine R S A) (incl : S ⊆ B) (sub : B ⊆ A) :
    ∃ ls, Base R A B ls ∧ ls.length ≤ 1 + 14*(B.card + S.card) := by
  classical
  let D := h.cut B incl
  have work (i : D.Chain) : ∃ ls : List (Link V), (ls.flatMap Link.route = line D i) ∧
      i.val.val.val ∈ ls.map Link.bot ∧
      (∀ l ∈ ls, l.top ∈ (D.reduced.parent i.val).val.val :: ls.map Link.bot) ∧
      ls.length ≤ 14 ∧ ∀ l ∈ ls, l.Safe R.parent B := by
    obtain ⟨xs,head,tail⟩ := line_head D i
    have arc := line_up D i
    rw [head] at arc ⊢

    have clear (x : V) (hx : x ∈ xs) : x ∉ B := by
      obtain ⟨y,rfl,hy⟩ := tail x hx
      exact fun he => hy (Finset.mem_union_left _ he)
    obtain ⟨ls,c⟩ := shorten arc clear
    exact ⟨ls,c.cover,c.first,c.parent,c.limit,c.safe⟩
  choose part cover bot top bound safe using work
  let heads := (Finset.univ : Finset D.Chain).toList
  let ls := Link.plain R.parent R.root :: heads.flatMap part
  have inside (i : D.Chain) : part i ⊆ ls := fun _ hx =>
    mem_cons_of_mem _ (mem_flatMap.mpr ⟨i,by simp [heads],hx⟩)
  have retained (y : D.Kept) : y.val.val ∈ ls.map Link.bot := by
    by_cases hr : y = D.reduced.root
    · subst y
      exact mem_cons_self
    · let i : D.Chain := ⟨y,hr⟩
      exact List.map_subset _ (inside i) (bot i)
  refine ⟨ls,⟨?_,?_,?_,?_⟩,?_⟩
  · have eq : ls.flatMap Link.route = R.root :: heads.flatMap (line D) := by
      rw [show ls = _ :: _ from rfl,flatMap_cons,Link.plain_route,flatMap_assoc]
      simp only [cover]
      rfl
    rw [eq]
    exact line_perm D
  · exact fun x hx => retained ⟨⟨x,sub hx⟩,Finset.mem_union_left _ hx⟩
  · intro l hl
    rcases mem_cons.mp hl with rfl | hl
    · rw [Link.plain_top,R.fixed]
      exact mem_cons_self
    obtain ⟨i,_,hi⟩ := mem_flatMap.mp hl
    rcases mem_cons.mp (top i _ hi) with he | he
    · rw [he]
      exact retained _
    · exact List.map_subset _ (inside i) he

  · intro l hl
    rcases mem_cons.mp hl with rfl | hl
    · exact Link.plain_safe ..
    obtain ⟨i,_,hi⟩ := mem_flatMap.mp hl
    exact safe _ _ hi
  · have one : heads.length ≤ B.card + S.card := by
      unfold heads
      rw [Finset.length_toList,Finset.card_univ,D.reduced.card_index]
      exact (Nat.sub_le ..).trans (h.size B incl)
    have := flatMap_length heads part bound
    rw [show ls = _ :: _ from rfl,length_cons]
    omega

#print axioms compress

end Spine
end Cut.Compress
