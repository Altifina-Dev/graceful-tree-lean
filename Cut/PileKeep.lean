import Cut.PileLabel

/-!
For each smaller pile retain a witness of a positive demand.
Keeping a second leaf precisely for positive even piles makes
the remaining requests pairable.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {R : Rooting V} {K : Finset V} {u v : V}

def keep (n : ℕ) := if n = 0 then 0 else 2 - n%2

theorem keep_spec (n : ℕ) :
    keep n ≤ n ∧ keep n ≤ 2 ∧ (0 < n → 0 < keep n) ∧ Even (n - keep n) := by
  rw [Nat.even_iff]
  unfold keep
  split <;> omega

noncomputable def inner (T : SimpleGraph V) [DecidableRel T.Adj] :=
  (univ.filter fun v => T.degree v = 1)ᶜ

@[simp] theorem inner_mem {x : V} : x ∈ inner T ↔ T.degree x ≠ 1 := by simp [inner]

theorem inner_card (T : SimpleGraph V) [DecidableRel T.Adj] :
    (inner T).card = Fintype.card V - leaves T := by rw [inner,card_compl]; rfl

structure Trim (T : SimpleGraph V) [DecidableRel T.Adj] (R : Rooting V) (K : Finset V)
    (u v : V) : Prop extends Prune T R K where
  size : Fintype.card K ≤ 3 * (Fintype.card V - leaves T)
  first : demand T K u = (pile T u).card
  last : demand T K v = (pile T v).card
  even : ∀ x, x ≠ u → x ≠ v → Even (demand T K x)
  witness : ∀ x, x ≠ u → x ≠ v → (pile T x).Nonempty → ∃ y ∈ K, y ∈ pile T x
  clear : ∀ y ∈ K, y ∈ pile T u ∨ y ∈ pile T v → False

theorem trim (b : Based T R) (u v : V) : ∃ K : Finset V, Trim T R K u v := by
  let k (x : V) := if x = u ∨ x = v then 0 else keep (pile T x).card
  have maxk (x) : k x ≤ (pile T x).card := by
    unfold k
    split
    · exact Nat.zero_le _
    exact (keep_spec _).1
  choose L sub len using fun x => exists_subset_card_eq (maxk x)
  let K := inner T ∪ (inner T).biUnion L
  have retain (x : V) (h : T.degree x ≠ 1) : x ∈ K :=
    mem_union_left _ (inner_mem.mpr h)
  have eqv (x y : V) (h : y ∈ pile T x) : y ∈ K ↔ y ∈ L x := by
    obtain ⟨leaf,rfl⟩ := b.in_pile.mp h
    constructor
    · intro hy
      rcases mem_union.mp hy with hn|hb
      · exact (inner_mem.mp hn leaf).elim
      obtain ⟨z,_,hz⟩ := mem_biUnion.mp hb
      exact ((b.in_pile.mp (sub z hz)).2.symm ▸ hz)
    exact fun hy => mem_union_right _ (mem_biUnion.mpr
      ⟨_,inner_mem.mpr (b.parent_not_leaf y),hy⟩)
  have count (x) : demand T K x = (pile T x).card - k x := by
    have e : pile T x \ K = pile T x \ L x := by
      ext y
      simp only [mem_sdiff]
      exact and_congr_right (fun hy => not_congr (eqv _ _ hy))
    rw [demand,e,card_sdiff_of_subset (sub _),len]
  have clear (x y) (hx : x = u ∨ x = v) (hy : y ∈ K) (h : y ∈ pile T x) : False := by
    have pos := card_pos.mpr (show (L x).Nonempty from ⟨y,(eqv x y h).mp hy⟩)
    rw [len,show k x = 0 from if_pos hx] at pos
    omega
  refine ⟨K,⟨⟨b,retain⟩,?_,by simp [count,k],by simp [count,k],?_,?_,?_⟩⟩
  · have cost : ((inner T).biUnion L).card ≤ (inner T).card * 2 := by
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _x ∈ inner T, 2 := by
          apply sum_le_sum
          intro x _
          rw [len]
          unfold k
          split
          · omega
          exact (keep_spec _).2.1
        _ = _ := by simp
    rw [Fintype.card_coe,← inner_card]
    exact (card_union_le _ _).trans (by omega)
  · intro x hu hv
    rw [count,show k x = keep (pile T x).card from if_neg (not_or.mpr ⟨hu,hv⟩)]
    exact (keep_spec _).2.2.2
  · intro x hu hv hp
    have pos : 0 < (L x).card := by
      rw [len,show k x = keep (pile T x).card from if_neg (not_or.mpr ⟨hu,hv⟩)]
      exact (keep_spec _).2.2.1 (card_pos.mpr hp)
    obtain ⟨y,hy⟩ := card_pos.mp pos
    exact ⟨y,(eqv x y (sub _ hy)).mpr hy,sub _ hy⟩
  · intro y hy hp
    exact hp.elim (clear u y (.inl rfl) hy) (clear v y (.inr rfl) hy)

end Cut.Piles
