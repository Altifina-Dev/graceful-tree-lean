import Cut.MixGroupObject

/-!
Normalize the simultaneous selection by a fixed multiple of M.
All dependency and list bounds are uniform at this scale. The
number of menu coordinates is linear, although the exponent
for the list count may depend on the neighbor bound.
-/

namespace Cut.MixSelect.LibraryAccess
open MixMark MixMenu MixRepair Finset
open scoped Classical
noncomputable section

def overhead (r D : ℕ) := 1000*(width r+1)*(1+width r)+2*D+1000

theorem overhead_large (r D : ℕ) : 1000 ≤ overhead r D := Nat.le_add_left _ _

theorem enough_objects {C : Type*} [Fintype C] {M : ℕ} (path : Bool) (r D : ℕ)
    (pos : 1 ≤ M) (small : Fintype.card C ≤ 2*M) :
    Fintype.card (Object C path M) + D*M ≤ overhead r D*M := by
  rw [Fintype.card_sum,overhead,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]
  have := numbers_card path M
  omega

theorem enough_draws {path : Bool} {M r : ℕ} {K : ℤ}
    (p : Library path M K r) (c : Rates (width r)) (D : ℕ) :
    Fintype.card (p.pool.store.book.Coord c) + 2*(D*M) ≤ overhead r D*M := by
  have cmp := p.pool.store.book.coord_size c
  have n := p.count
  rw [Int.toNat_natCast] at n
  have h : Fintype.card (p.pool.store.book.Coord c) ≤
      1000*(width r+1)*(1+width r)*M := by
    rw [show 1000*(width r+1)*(1+width r)*M = 1000*M*(width r+1)*(1+width r) by ring]
    exact cmp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ n))
  rw [overhead,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]
  omega

theorem enough_lists {M n d Δ t : ℕ} (pos : 1 ≤ M) (big : 1000*M ≤ n)
    (small : t ≤ 10*M) :
    t + Library.quota M d Δ ≤ n^(25+d+Δ) := by
  let k := 24+d+Δ
  have np : 0 < n := by omega
  have base {x h : ℕ} (a : x ≤ n) (b : h ≤ k) : x^h ≤ n^k :=
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right np b)
  have h1 : M ≤ n^k := by simpa using base (x := M) (by omega) (h := 1) (by unfold k; omega)
  have h2 := base (x := M) (by omega) (h := 2) (by unfold k; omega)
  have h3 := base (x := 2*M) (by omega) (h := 3) (by unfold k; omega)
  have h4 := base (x := 200*M) (by omega) (h := 24) (by unfold k; omega)
  have h5 := base (x := 5*M) (by omega) (h := d+1) (by unfold k; omega)
  have h6 := base (x := 5*M) (by omega) (h := Δ+1) (by unfold k; omega)
  rw [show 25+d+Δ = k+1 by unfold k; omega,pow_succ]
  refine le_trans (b := n^k*1000) ?_ (Nat.mul_le_mul_left _ (by omega))
  unfold Library.quota
  omega

#print axioms enough_draws
#print axioms enough_lists

end
end Cut.MixSelect.LibraryAccess
