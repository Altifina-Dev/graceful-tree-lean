import Cut.SiteOrder

/-!
Weight is needed on the scale of the order after pruning.
Count all excluded piles by charging fewer than K to each
nonleaf. The one exceptional pile keeps weight zero.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {R : Rooting V} {x : V} {K C : ℕ}

noncomputable def sites (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ) :=
  (inner T).filter (fun v => K ≤ pileSize T v)

noncomputable def supply (T : SimpleGraph V) [DecidableRel T.Adj] (x v : V) :=
  if v = x then 0 else pileSize T v

def charge (C : ℕ) := C + C*(1+C)

def siteRatio (C K : ℕ) := Root.Λ * ((1+charge C)*(1+K)) + 1

theorem siteRatio_pos (C K : ℕ) : 0 < siteRatio C K := Nat.succ_pos _

theorem initial_small (b : Based T R) (K : ℕ) :
    (pruned T (sites T K)).card ≤ (1+K)*(inner T).card := by
  rw [b.grow_order (show sites T K ⊆ inner T from filter_subset _ _),
    b.pruned_inner,add_mul,one_mul]
  apply Nat.add_le_add_left
  calc
    _ ≤ (inner T \ sites T K).card • K := by
      apply sum_le_card_nsmul
      intro v hv
      obtain ⟨h,n⟩ := mem_sdiff.mp hv
      exact le_of_not_ge (fun e => n (mem_filter.mpr ⟨h,e⟩))
    _ ≤ _ := by
      rw [smul_eq_mul,mul_comm K]
      exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)

structure Spread (T : SimpleGraph V) [DecidableRel T.Adj] (x : V) (C K : ℕ) : Prop where
  tree : T.IsTree
  someInner : 1 ≤ (inner T).card
  ratio : siteRatio C K * (inner T).card ≤ Fintype.card V - 1
  largest : ∀ y, pileSize T y ≤ pileSize T x
  apart : Fintype.card V ≤ Root.Λ * (Fintype.card V - pileSize T x)
  bounded : ∀ y, x ≠ y → pileSize T y < 100*Root.Λ*(inner T).card

namespace Spread
variable (h : Spread T x C K)
include h

theorem based : ∃ R : Rooting V, Based T R := by
  obtain ⟨v,hv⟩ := card_pos.mp h.someInner
  obtain ⟨R,e,g⟩ := Rooting.exists_graph h.tree v
  exact ⟨R,g,by rw [e]; exact inner_mem.mp hv⟩

theorem surplus (b : Based T R) :
    (1+charge C)*(pruned T (sites T K)).card < Fintype.card V - pileSize T x := by
  have hn := h.ratio
  have pos := h.someInner
  rw [siteRatio,add_mul,one_mul,mul_assoc,mul_assoc] at hn
  by_contra! hsmall
  have a := Nat.mul_le_mul_left (1+charge C) (initial_small b K)
  have := h.apart.trans (Nat.mul_le_mul_left _ (hsmall.trans a))
  omega

theorem largest_site (b : Based T R) (k : 2 ≤ K) : x ∈ sites T K := by
  by_cases hx : K ≤ pileSize T x
  · exact mem_filter.mpr ⟨inner_mem.mpr (root_not_leaf (k.trans hx)),hx⟩
  have emp : sites T K = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hx ((mem_filter.mp hv).2.trans (h.largest v))
  have hs := h.surplus b
  rw [emp,add_mul,one_mul] at hs
  have he := b.pruned_order ∅
  rw [sum_empty,add_zero] at he
  omega

theorem enough (b : Based T R) (k : 2 ≤ K) :
    charge C * (pruned T (sites T K)).card ≤ ∑ v ∈ sites T K, supply T x v := by
  let S := sites T K
  have hh : x ∈ S := h.largest_site b k
  have e : (∑ v ∈ S.erase x, pileSize T v) = ∑ v ∈ S.erase x, supply T x v := by
    apply sum_congr rfl
    intro v hv
    exact (if_neg (mem_erase.mp hv).1).symm
  have eq := b.pruned_order S
  rw [← sum_erase_add _ _ hh,e] at eq
  have hs := h.surplus b
  rw [add_mul,one_mul] at hs
  rw [← sum_erase_add _ _ hh,show supply T x x = 0 from if_pos rfl,add_zero]
  unfold S at *
  omega

end Spread
end Cut.Piles
