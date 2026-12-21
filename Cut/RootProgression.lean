import Cut.RootTrial

/-!
Select a parameter in a specified arithmetic progression strictly
inside the available interval.
-/

namespace Cut.Root

open Finset

def need (us : List ℕ) := 300000*(us.length+1)+2

def ample (b : ℕ) (us : List ℕ) := 2*modulus*need us ≤ b

theorem ample_of_count {s b : ℕ} {us : List ℕ} (size : us.length+1 ≤ 100*s)
    (room : factor*s ≤ b) : ample b us := by
  have : 0 < s := by omega
  unfold ample need modulus
  unfold factor at room
  omega

theorem progression (us : List ℕ) {ls : List Line} (hl : Line.good ls)
    {a b d r : ℕ} (hr : r < d) (room : a + d*need us ≤ b) :
    ∃ t : ℕ, a < t ∧ t < b ∧ t % d = r ∧
      ∀ xs : List ℕ, ls.map (Line.eval t) = xs.map Line.twice → Fresh us xs := by
  have hd : 0 < d := by omega
  let f (i : ℕ) := a/d*d+r+d*(i+1)
  have f_inj : Function.Injective (fun i => (f i:ℤ)) := by
    intro x y he
    have := Int.ofNat_inj.mp he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel this))
  let T := (range (need us - 1)).image (fun i => (f i:ℤ))
  have ht : 300000*(us.length+1) < T.card := by
    rw [show T = _ from rfl,card_image_of_injective _ f_inj,card_range,need]
    omega
  obtain ⟨t,tm,h⟩ := Line.trials us hl T ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp tm
  have hi := mem_range.mp hi
  refine ⟨f i,?_,?_,?_,h⟩
  · have := Nat.lt_mul_div_succ a hd
    rw [Nat.mul_succ,Nat.mul_comm d (a/d)] at this
    unfold f
    rw [Nat.mul_succ]
    omega
  · have le := Nat.mul_le_mul_left d (show i+1+1 ≤ need us by omega)
    rw [Nat.mul_succ d (i+1)] at le
    unfold f
    have := Nat.div_mul_le_self a d
    omega
  · unfold f
    rw [Nat.add_mul_mod_self_left,Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,
      Nat.mod_mod,Nat.mod_eq_of_lt hr]

theorem single (us : List ℕ) {G : ℕ} (h : ample G us) :
    ∃ x, 2*G < x ∧ x < 3*G ∧ modulus ∣ x ∧ Fresh us [x] := by
  have good : Line.good [(0,2)] := by
    refine ⟨by decide,?_,by simp⟩
    simp [Line.regular]
  have hi : 0 < modulus := by decide
  unfold ample at h
  have hc : 2*G+modulus*need us ≤ 3*G := by rw [Nat.mul_assoc] at h; omega
  obtain ⟨x,le,lt,e,f⟩ := progression us good hi hc
  exact ⟨x,le,lt,Nat.dvd_of_mod_eq_zero e,f [x] (by simp [Line.eval,Line.twice])⟩

#print axioms single

end Cut.Root
