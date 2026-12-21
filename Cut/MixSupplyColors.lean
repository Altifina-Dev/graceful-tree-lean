import Cut.MixSupplyHubs

/-!
Select one class from a fixed finite collection. Classes may overlap
and the selected class will be the same throughout the sequence.
-/

namespace Cut.MixSupply
open Filter Finset
open scoped Classical

variable {T : Family}

theorem finite_choice {α : Type*} [Fintype α] (s : Sets T)
    (linear : Linear (orders T) (fun i => (s i).card))
    (p : ∀ i, (T i).V → α → Prop)
    (cover : ∀ i, ∀ x ∈ s i, ∃ a, p i x a) :
    ∃ a, Linear (orders T) (fun i => ((s i).filter (fun x => p i x a)).card) := by
  by_contra! h
  obtain ⟨d,hlin⟩ := linear
  let m := Fintype.card α
  let c (i : ℕ) (a : α) := (s i).filter (fun x => p i x a)
  have every : ∀ᶠ i in U, ∀ a, d*m*(c i a).card < (T i).size := by
    refine eventually_all.mpr ?_
    intro a
    exact ((tiny_or_linear _ _).resolve_right (h a)) (d*m)
  obtain ⟨i,lin,small⟩ := (hlin.and every).exists
  have sub : s i ⊆ univ.biUnion (c i) := by
    intro x hx
    obtain ⟨a,ha⟩ := cover i x hx
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hx,ha⟩⟩
  have pos : 0 < (s i).card :=
    Nat.pos_of_mul_pos_left (lt_of_lt_of_le (T i).size_pos lin)
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨z,_⟩ := cover i x hx
  obtain ⟨a,_,maximal⟩ := exists_max_image univ (fun a => (c i a).card)
    (show (univ : Finset α).Nonempty from ⟨z,mem_univ _⟩)
  have size := card_le_card sub
  have cmp := size.trans (card_biUnion_le_card_mul _ _ _ maximal)
  rw [card_univ] at cmp
  apply (small a).not_ge
  rw [Nat.mul_assoc]
  exact lin.trans (Nat.mul_le_mul_left _ cmp)

theorem disjoint_loss {f x : ℕ → ℕ} (a : Mixed T) (g : Grows f)
    (le : ∀ i, f i*x i ≤ (T i).size) : Tiny (orders T) x := by
  intro d
  refine ((g (2*d)).and (a.grows 1)).mono ?_
  intro i h
  have cmp := (Nat.mul_le_mul_right _ h.1).trans (le i)
  rw [Nat.mul_assoc] at cmp
  unfold orders at *
  omega

theorem retain {s r : Sets T}
    (a : Linear (orders T) (fun i => (s i).card))
    (small : Tiny (orders T) (fun i => (r i).card)) :
    Linear (orders T) (fun i => (s i \ r i).card) := by
  apply a.keep small
  exact Eventually.of_forall fun i => by
    have := le_card_sdiff (r i) (s i)
    omega

#print axioms finite_choice
#print axioms disjoint_loss

end Cut.MixSupply
