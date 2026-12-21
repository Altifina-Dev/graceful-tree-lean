import Cut.MixInputRosterBand

/-!
Choose the exchange count as a fixed fraction of the tree order.
The fraction is fixed before the opening length. Retaining enough
slack in the initial supply accounts for the placed and omitted
vertices when we choose the windows.
-/

namespace Cut.MixSupply
open Filter Finset

theorem Linear.portion {N x : ℕ → ℕ} (a : Linear N x) (g : Grows N) (s : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ᶠ i in U, N i ≤ 2*B*(N i/B) ∧ s*(N i/B) ≤ x i := by
  obtain ⟨b,v⟩ := a
  let B := (b+1)*s+1
  have p : 0 < B := Nat.succ_pos _
  refine ⟨B,p,(v.and (g B)).mono ?_⟩
  rintro i ⟨h,large⟩
  have pos : 1 ≤ N i/B := (Nat.le_div_iff_mul_le p).mpr (by simpa using large)
  constructor
  · have := Nat.mul_le_mul_left B pos
    have := Nat.mod_add_div (N i) B
    have := Nat.mod_lt (N i) p
    rw [Nat.mul_assoc]
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos b)
  rw [← Nat.mul_assoc]
  have low : (b+1)*s ≤ B := Nat.le_succ _
  exact ((Nat.mul_le_mul_right _ low).trans (Nat.mul_div_le _ _)).trans
    (h.trans (Nat.mul_le_mul_right _ (Nat.le_succ b)))

#print axioms Linear.portion

end Cut.MixSupply

namespace Cut.MixInput
open MixSupply MixClose MixOpen Finset Filter
open scoped Classical
noncomputable section

variable {N a B L S Z : ℕ}

theorem portion_room (bp : 0 < B) (large : B*Z ≤ a) (small : a*S ≤ N) : Z*S ≤ N/B := by
  rw [Nat.le_div_iff_mul_le bp,Nat.mul_comm,← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ large).trans small

variable {T : Tree} {H P m : Finset T.V} {p q : T.V → ℤ}
    {X M d K k w l a b : ℕ}

theorem site_sound (s : Sites T L H p) (e : Set.EqOn q p H)
    (f : Frame T H P q X S M) : (⟨P,q⟩ : Board T).Sound X S M := by
  obtain ⟨y,hy,z⟩ := s.zero
  exact ⟨{f with old := empty_subset _},mem_image.mpr ⟨y,f.old hy,(e hy).trans z⟩⟩

theorem site_range (s : Sites T L H p) (e : Set.EqOn q p H) :
    ∀ x ∈ H, 0 ≤ q x ∧ q x ≤ (5*H.card : ℤ)*stride L := by
  intro x hx
  rw [e hx]
  exact ⟨(s.range x hx).1,(s.range x hx).2.1⟩

theorem lost_mobile (loss : Loss T P m a b) : (mᶜ).card ≤ P.card+a := by
  have cmp := loss.count
  rw [omitted,card_compl] at cmp
  rw [card_compl]
  have := card_union_le P m
  omega

#print axioms portion_room
#print axioms site_sound
#print axioms site_range
#print axioms lost_mobile

end
end Cut.MixInput
