import Cut.MixOpenOrdered

/-!
For any fixed factor D the local supplier label at position i
is eventually at most i / D. The assertion includes the first
position, where the supplier has label zero.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {A B C H F S : Finset T.V} {L K m D d : ℕ}
    {p : T.V → ℤ} {r : ℕ → T.V}

theorem Stock.uniform (a : Stock T A S L m p)
    (o : Order S (fun x => p (T.R.parent x)) r) (large : 60*D*L^3 ≤ m)
    {i : ℕ} (h : i < S.card) :
    D*(p (T.R.parent (r i))).toNat ≤ i := by
  let x := T.R.parent (r i)
  have yes : x ∈ A := a.group _ (o.mem h)
  by_cases z : p x ≤ 0
  · rw [show (p (T.R.parent (r i))).toNat = 0 by change (p x).toNat = 0; omega,Nat.mul_zero]
    exact Nat.zero_le _
  let Y := A.filter (fun v => p v < p x)
  obtain ⟨y,hy,e⟩ := a.zero
  have pos : 0 < Y.card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,by omega⟩⟩
  have top : p x ≤ cap L (2*Y.card) := (a.ranked x yes).trans
    (cap_mono _ (show Y.card + 1 ≤ 2*Y.card by omega))
  unfold cap stride at top
  have cmp : (p x).toNat ≤ 60*Y.card*L^3 := by
    have le : p x ≤ ((60*Y.card*L^3 : ℕ) : ℤ) := by
      push_cast at top ⊢
      exact top.trans (le_of_eq (by ring))
    omega
  apply (Nat.mul_le_mul_left D cmp).trans
  rw [show D*(60*Y.card*L^3) = 60*D*L^3*Y.card by ring]
  exact (Nat.mul_le_mul_right _ large).trans (a.charged o i)

theorem copy_stock
    (a : LeafSites T B (C.image T.R.parent) F L K d H p)
    (hub : ∀ x ∈ C, T.R.parent x ∈ B)
    (enough : ∀ x ∈ C, m ≤ (T.down C (T.R.parent x)).card) :
    Stock T (C.image T.R.parent) C L m p := by
  refine ⟨fun _ h => mem_image_of_mem _ h,?_,?_,a.first,a.ranked.rank⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact enough x hx
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact (a.range _ (a.hubs (hub _ hx))).1

theorem path_stock (a : PathSites T L m H p) :
    ∃ S : Finset T.V, Stock T (T.suppliers m) S L m p ∧ S ⊆ T.leaf ∧
      S.card = T.stock m ∧ 2*S.card ≤ T.leaf.card := by
  let A := T.suppliers m
  have pick (x) (hx : x ∈ A) :
      ∃ s ⊆ pile T.G x, (s : Finset T.V).card = T.quota m x := by
    have := (T.quota_bound _ hx).2
    exact exists_subset_card_eq (by omega)
  choose! f sub size using pick
  let S := A.biUnion f
  have source (x) (hx : x ∈ A) (y) (hy : y ∈ f x) :
      y ∈ T.leaf ∧ T.R.parent y = x := T.leaf_pile.mp (sub _ hx hy)
  have dis : (A : Set T.V).PairwiseDisjoint f := by
    intro x hx z hz ne
    exact disjoint_left.mpr fun y hy h =>
      ne ((source _ hx y hy).2.symm.trans (source _ hz y h).2)
  have total : S.card = T.stock m :=
    (card_biUnion dis).trans (sum_congr rfl size)
  refine ⟨S,⟨?_,?_,?_,a.first,a.ranked.rank⟩,?_,total,?_⟩
  · intro y hy
    obtain ⟨x,hx,w⟩ := mem_biUnion.mp hy
    rw [(source x hx y w).2]
    exact hx
  · intro x hx
    apply (T.quota_bound _ hx).1.trans
    rw [← size x hx]
    apply card_le_card
    intro y hy
    exact T.mem_down.mpr ⟨mem_biUnion.mpr ⟨x,hx,hy⟩,(source _ hx y hy).2⟩
  · intro x hx
    exact (a.range x (a.lower (T.parents_sites (mem_filter.mp hx).1))).1
  · intro y hy
    obtain ⟨x,hx,w⟩ := mem_biUnion.mp hy
    exact (source x hx y w).1
  rw [total,Tree.stock,mul_sum,← T.leaf_total]
  exact (sum_le_sum (fun x hx => (T.quota_bound _ hx).2)).trans
    (sum_le_sum_of_subset (filter_subset _ _))

#print axioms Stock.uniform
#print axioms path_stock
#print axioms copy_stock

end Cut.MixOpen
