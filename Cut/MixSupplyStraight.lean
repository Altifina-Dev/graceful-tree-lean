import Cut.MixSupplyPacking

/-!
Count long bare approaches to branch vertices without constructing
a suppressed tree. Each of the D strict ancestors of a branch on
such an approach still has a unique child. Approaches of this kind
are therefore disjoint.
-/

namespace Cut.MixSupply.Tree
open G57 Finset
open scoped Classical

variable (T : Tree)

def up (x : T.V) (n : ℕ) := T.R.parent^[n] x

theorem up_zero (x : T.V) : T.up x 0 = x := rfl

theorem up_succ (x : T.V) (n : ℕ) : T.up x (n+1) = T.R.parent (T.up x n) :=
  Function.iterate_succ_apply' _ _ _

theorem up_add (x : T.V) (m n : ℕ) : T.up (T.up x m) n = T.up x (m+n) := by
  rw [Nat.add_comm]
  exact (Function.iterate_add_apply _ _ _ _).symm

theorem up_edge (x : T.V) : x = T.R.parent x ∨ T.G.Adj x (T.R.parent x) := by
  by_cases e : x = T.R.root
  · exact .inl (by rw [e,T.R.fixed])
  exact .inr (T.based.adj e)

theorem up_reach (x : T.V) (n : ℕ) : T.Reach n x (T.up x n) := by
  induction n with
  | zero => exact .start _
  | succ n ih =>
    rw [T.up_succ]
    exact ih.step (T.up_edge _)

def Jump (D : ℕ) (x : T.V) :=
  ∃ n : ℕ, 0 < n ∧ n ≤ D ∧ (T.up x n = T.R.root ∨ 3 ≤ T.G.degree (T.up x n))

variable {T} {D m n : ℕ} {x y : T.V}

theorem unique_approach (a : 3 ≤ T.G.degree x) (b : 3 ≤ T.G.degree y)
    (u : ¬T.Jump D x) (v : ¬T.Jump D y) (i : m ≤ D) (j : n ≤ D)
    (eq : T.up x m = T.up y n) : x = y ∧ m = n := by
  induction m generalizing n with
  | zero =>
    by_cases zero : n = 0
    · subst n
      exact ⟨eq,rfl⟩
    exact (v ⟨n,by omega,j,.inr (by rw [← eq]; exact a)⟩).elim
  | succ m ih =>
    cases n with
    | zero =>
      exact (u ⟨m+1,by omega,i,.inr (by rw [eq]; exact b)⟩).elim
    | succ n =>
      have nr : T.up x (m+1) ≠ T.R.root := fun h => u ⟨_,by omega,i,.inl h⟩
      have low : T.G.degree (T.up x (m+1)) ≤ 2 := by
        by_contra! h
        exact u ⟨_,by omega,i,.inr h⟩
      have same := T.down_unique nr low (T.up_succ x m).symm
        ((T.up_succ y n).symm.trans eq.symm)
      obtain ⟨e,k⟩ := ih (by omega) (by omega) same
      exact ⟨e,by omega⟩

theorem straight_bound (T : Tree) (s : Finset T.V) (D : ℕ)
    (branch : ∀ x ∈ s, 3 ≤ T.G.degree x) :
    D*(s.filter (fun x => ¬T.Jump D x)).card ≤ T.size := by
  let bare := s.filter (fun x => ¬T.Jump D x)
  let f (z : ℕ × T.V) := T.up z.2 z.1
  have inj : Set.InjOn f (↑(range D ×ˢ bare) : Set (ℕ × T.V)) := by
    rintro ⟨m,x⟩ hx ⟨n,y⟩ hy e
    obtain ⟨i,u⟩ := mem_product.mp hx
    obtain ⟨j,v⟩ := mem_product.mp hy
    obtain ⟨sx,a⟩ := mem_filter.mp u
    obtain ⟨sy,b⟩ := mem_filter.mp v
    obtain ⟨h,k⟩ := unique_approach (branch _ sx) (branch _ sy) a b
      (mem_range.mp i).le (mem_range.mp j).le e
    exact Prod.ext k h
  have bound := card_le_univ ((range D ×ˢ bare).image f)
  rw [card_image_of_injOn inj,card_product,card_range] at bound
  exact bound

#print axioms straight_bound

end Cut.MixSupply.Tree
