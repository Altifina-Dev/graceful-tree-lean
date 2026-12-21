import Cut.MixOpenTemplate

/-!
Windows ending at leaves. It suffices to check that the parents
are distinct and pairwise nonadjacent, since no other vertex of
the tree is adjacent to a window leaf.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open MixWeight (Pos retained Role Case)
open scoped Classical
noncomputable section

variable {T : Tree} {F : Board T} {H m A B : Finset T.V}
    {w n D d : ℕ} {x : T.V}

theorem Candidate.no_contact (a : Disjoint m F.P) (h : x ∈ m)
    (all : ∀ y, T.G.Adj x y → y ∈ m) (deg : T.G.degree x = d) :
    Candidate F m (d,false) x := by
  refine ⟨h,fun y e => .inl (all y e),deg.trans (Nat.add_zero _).symm,?_⟩
  constructor
  · rintro ⟨y,hy,e⟩
    exact (disjoint_left.mp a (all y e) hy).elim
  exact fun h => by contradiction

theorem Limited.none {u : Fin w → T.V} (off : ∀ i, ∀ y ∈ F.P, ¬ T.G.Adj (u i) y) :
    Limited F u n := by
  right
  intro a
  have empty : load F u a = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨_,y,m,e,_⟩ := mem_filter.mp hi
    exact off _ _ m e
  rw [empty,card_empty]
  exact Nat.zero_le _

def pair (T : Tree) (v : Fin w → T.V) (i : Fin w) (j : Pos false) :=
  if j.val = 0 then T.R.parent (v i) else v i

structure PairFamily (F : Board T) (m : Finset T.V)
    (w D n : ℕ) (v : Fin w → T.V) : Prop where
  leaf : ∀ i, v i ∈ T.leaf
  mobile : ∀ i, v i ∈ m ∧ T.R.parent (v i) ∈ m
  different : Function.Injective (fun i => T.R.parent (v i))
  no : ∀ i k, ¬ T.G.Adj (T.R.parent (v i)) (T.R.parent (v k))
  degree : ∀ i, T.G.degree (T.R.parent (v i)) ≤ D
  positive : 1 ≤ D
  limited : Limited F (fun i => T.R.parent (v i)) n

namespace PairFamily
variable {v : Fin w → T.V} (h : PairFamily F m w D n v)
include h

theorem vertex (i j) : T.R.parent (v i) ≠ v j := by
  intro e
  exact T.mem_core.mp (e ▸ T.parent_core) (T.mem_leaf.mp (h.leaf j))

theorem leaf_inj : Function.Injective v := fun _ _ e => h.different (congrArg T.R.parent e)

theorem parent_adj (i k) : T.G.Adj (T.R.parent (v i)) (v k) ↔ i = k := by
  rw [SimpleGraph.adj_comm,leaf_adj (h.leaf k)]
  exact ⟨fun e => (h.different e).symm,fun e => by rw [e]⟩

theorem template : Template F m false w D n (pair T v) := by
  have two : ∀ j : Pos false, j = ⟨0,by decide⟩ ∨ j = ⟨1,by decide⟩ := by decide
  refine ⟨?_,?_,?_,?_,?_,?_,by simp,h.limited⟩
  · intro i j
    unfold pair
    split
    · exact (h.mobile i).2
    exact (h.mobile i).1
  · intro i j k l e
    unfold pair at e
    rcases two j with rfl|rfl <;> rcases two l with rfl|rfl <;> simp only [↓reduceIte,Nat.one_ne_zero] at e
    · exact ⟨h.different e,rfl⟩
    · exact (h.vertex _ _ e).elim
    · exact (h.vertex _ _ e.symm).elim
    exact ⟨h.leaf_inj e,rfl⟩
  · intro i j k l
    rcases two j with rfl|rfl <;> rcases two l with rfl|rfl
    · simp [pair,beside,h.no]
    · simp [pair,beside,h.parent_adj]
    · rw [SimpleGraph.adj_comm]
      simp [pair,beside,h.parent_adj,eq_comm]
    simp only [pair,beside,↓reduceIte,Nat.one_ne_zero]
    exact iff_of_false (fun e => h.vertex i k ((leaf_adj (h.leaf i)).mp e)) (by simp)
  · intro _ i j eq
    simp [pair,eq,MixWeight.Reserve.first]
  · intro i j no y e
    change ¬ (j.val = 0 ∨ _) at no
    rw [pair,if_neg (not_or.mp no).1,leaf_adj (h.leaf i)] at e
    exact ⟨MixWeight.Reserve.first false,e.symm⟩
  intro i j
  rcases two j with rfl|rfl
  · exact h.degree _
  exact (T.mem_leaf.mp (h.leaf i)).le.trans h.positive

end PairFamily

#print axioms PairFamily.template

end
end Cut.MixOpen
