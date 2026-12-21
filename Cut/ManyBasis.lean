import Cut.ManyWeight

/-! A sparse additive basis on the high digits. Write the target as
a multiple of L plus a number whose middle base L digit is zero.
The two summands stay within L squared of half the target. -/

namespace Cut.Many
open Finset
noncomputable section

def Basis (b h : ℕ) (E : Finset ℤ) :=
  (∀ e ∈ E, 20*(E.card:ℤ)+10 ≤ e ∧ e ≤ (b:ℤ)) ∧
  ∀ n : ℕ, h < n → n ≤ b+1 → ∃ y ∈ E, ∃ z ∈ E,
    y + z = (n:ℤ) ∧ y < (n:ℤ) ∧ z < (n:ℤ)

theorem sparse_basis (L h : ℕ) (p : 4 ≤ L) (big : 200*L^2 ≤ h) :
    ∃ E, Basis (L^3) h E ∧ E.card ≤ 3*L^2 := by
  let d := L^2
  have lp : 0 < L := by omega
  have dp : 0 < d := by unfold d; positivity
  have ld : L ≤ d := by unfold d; nlinarith
  have up : L^3 = d*L := by unfold d; ring
  let X := ((range (L+1)) ×ˢ (range L)).image fun t => ((t.1*d+t.2 : ℕ):ℤ)
  let Y := (range (d+1)).image fun t => ((t*L : ℕ):ℤ)
  let E := (X ∪ Y).filter fun e => 60*(d:ℤ)+10 ≤ e ∧ e ≤ (↑(L^3:ℕ):ℤ)
  have size : E.card ≤ 3*d := by
    refine (card_filter_le _ _).trans ((card_union_le X Y).trans
      ((Nat.add_le_add (card_image_le (s := (range (L+1)) ×ˢ (range L)))
        (card_image_le (s := range (d+1)))).trans ?_))
    rw [card_product,card_range,card_range,card_range]
    unfold d
    nlinarith
  refine ⟨E,⟨?_,?_⟩,size⟩
  · intro e he
    have := (mem_filter.mp he).2
    omega
  intro n hn nb
  change 200*d ≤ h at big
  let a := (n/2)/d
  let y := a*d + n%L
  let z := n-y
  have small : a*d ≤ n/2 := Nat.div_mul_le_self _ _
  have near : n/2 < a*d + d := by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self _)
  have rem := Nat.mod_lt n lp
  have lo : 60*d+10 ≤ y := by unfold y; omega
  have hi : y < n := by unfold y; omega
  have zlo : 60*d+10 ≤ z := by unfold z y; omega
  have zhi : z < n := by unfold z; omega
  have inX : (y:ℤ) ∈ X := by
    have al : a ≤ L := by
      apply le_of_mul_le_mul_right _ dp
      rw [mul_comm L,← up]
      omega
    exact mem_image.mpr ⟨(a,n%L),mem_product.mpr ⟨mem_range.mpr (by simp; omega),
      mem_range.mpr rem⟩,rfl⟩
  have inY : (z:ℤ) ∈ Y := by
    have div : L ∣ z := by
      have eq : z = n / L * L - a*d := by
        have := Nat.mod_add_div n L
        rw [mul_comm L] at this
        unfold z y
        omega
      rw [eq]
      exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
    have dl : z/L ≤ d := by
      exact (Nat.div_le_div_right (show z ≤ L^3 by omega)).trans_eq (by
        rw [up,Nat.mul_div_cancel _ lp])
    exact mem_image.mpr ⟨z/L,mem_range.mpr (by omega),by rw [Nat.div_mul_cancel div]⟩
  exact ⟨y,mem_filter.mpr ⟨mem_union_left _ inX,by omega⟩,
    z,mem_filter.mpr ⟨mem_union_right _ inY,by omega⟩,by unfold z; omega,by omega,by omega⟩

#print axioms sparse_basis
end
end Cut.Many
