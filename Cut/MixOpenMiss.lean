import Cut.MixOpenLayers

/-!
Charge every vertex off the mobile set once. For the edge
accounting only vertices outside the placed set can contribute
missed incidences, so the degrees of the sites do not enter.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice MixClose Finset
open scoped Classical
noncomputable section

def omitted (T : Tree) (P m : Finset T.V) := (P ∪ m)ᶜ

structure Loss (T : Tree) (P m : Finset T.V) (a b : ℕ) : Prop where
  count : (omitted T P m).card ≤ a
  mass : T.mass (omitted T P m) ≤ b

variable {T : Tree} {H P J V m C : Finset T.V} {K a b c e : ℕ} {f : T.V → T.V}

theorem Loss.relax (h : Loss T P m a b) (ha : a ≤ c) (hb : b ≤ e) :
    Loss T P m c e := ⟨h.count.trans ha,h.mass.trans hb⟩

theorem Loss.size (h : Loss T P m a b) : T.size ≤ P.card + m.card + a := by
  have cmp := h.count
  rw [omitted,card_compl] at cmp
  have := card_union_le P m
  unfold Tree.size
  omega

theorem mass_union (T : Tree) (U V : Finset T.V) :
    T.mass (U ∪ V) ≤ T.mass U + T.mass V := by
  unfold Tree.mass
  exact Nat.le.intro sum_union_inter

theorem loss_two (u : omitted T P m ⊆ J ∪ C)
    (j : J.card ≤ a) (l : C.card ≤ b)
    (d : ∀ x ∈ J, T.G.degree x ≤ c) (r : ∀ x ∈ C, T.G.degree x ≤ e) :
    Loss T P m (a+b) (a*c + b*e) := by
  refine ⟨(card_le_card u).trans ((card_union_le _ _).trans (Nat.add_le_add j l)),?_⟩
  apply (T.mass_mono u).trans
  apply (mass_union T J C).trans
  exact Nat.add_le_add ((T.mass_bound _ _ d).trans (Nat.mul_le_mul_right _ j))
    ((T.mass_bound _ _ r).trans (Nat.mul_le_mul_right _ l))

theorem leaf_loss (sub : H ⊆ P) (cut : Split T.R H f K)
    (bound : ∀ x, x ∉ H → T.G.degree x ≤ K)
    (few : V.card ≤ 1) (small : J.card ≤ a) (deg : ∀ x ∈ J, T.G.degree x ≤ c) :
    Loss T P (freePart (T := T) H J f V) (a+K) (a*c + K*K) := by
  apply loss_two _ small (hold_card cut few) deg
  · intro x hx
    obtain ⟨v,hv,m⟩ := mem_biUnion.mp hx
    exact bound x (mem_piece.mp m).2.1
  intro x hx
  rw [omitted,mem_compl,mem_union,not_or,free_mem] at hx
  by_contra no
  rw [mem_union,not_or] at no
  exact hx.2 ⟨fun h => hx.1 (sub h),no⟩

#print axioms leaf_loss

end
end Cut.MixOpen
