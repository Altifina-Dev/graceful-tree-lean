import Cut.Scale

/-!
Numerical consequences of the joining budget. For h sufficiently
large the bounded permutations cost at most another h passes. The
opening cost and the transfer cost together are then at most N/a.
-/

namespace Cut.Count

variable {a G B P m N h k r s C D z : ℕ}

theorem free_fraction (hG : 10^7*a ≤ G) (hh : 4*P+8 ≤ h)
    (fit : Scale.Fits G B m N h)
    (hk : k ≤ 20 * (h+B*m)) (t R : ℕ) (hR : 128*R ≤ h+128)
    (size : N+1 ≤ 12000*(h*(h+B*m)) + (2*k-1)*(8*R+4*P+2*t)) :
    (a-1)*N ≤ a*((2*k-1)*(2*t)) := by
  let u := h+B*m
  have hp : (2*k-1)*(8*R+4*P) ≤ 80*(h*u) := by
    calc
      _ ≤ (40*u)*(2*h) := Nat.mul_le_mul (by unfold u; omega) (by omega)
      _ = _ := by ring
  have he : a*(12080*(h*u)) ≤ N := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (show a*12080 ≤ G by omega)).trans fit.lower
  rw [Nat.mul_add (2*k-1)] at size
  have bound : N ≤ 12080*(h*u) + (2*k-1)*(2*t) := by unfold u at *; omega
  have hb := Nat.mul_le_mul_left a bound
  rw [Nat.mul_add] at hb
  rw [Nat.sub_mul, Nat.one_mul]
  omega

theorem width_size (hC : 8192*G ≤ C) (hD : (128*D)^2 ≤ C) (hz : 1 ≤ z)
    (fit : Scale.Fits G B m N h) (hh : 3 ≤ h) (hk : h+B*m ≤ 64*k)
    (size : s = 1 ∨ N*s ≤ (2*B*m*D*z)^2) :
    N*s ≤ C*(2*k-1)^2*z^4 := by
  have hp : h+B*m ≤ 64*(2*k-1) := by omega
  have hzz : 1 ≤ z^4 := Nat.one_le_pow 4 z hz
  rcases size with rfl | size
  · rw [Nat.mul_one]
    calc
      _ ≤ 2*G*(h*(h+B*m)) := Scale.upper_twice fit hh
      _ ≤ 2*G*((64*(2*k-1))*(64*(2*k-1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hp)
      _ = 8192*G*(2*k-1)^2 := by ring
      _ ≤ C*(2*k-1)^2 := Nat.mul_le_mul_right _ hC
      _ ≤ _ := Nat.le_mul_of_pos_right _ hzz
  · have hb : 2*B*m ≤ 128*(2*k-1) := by rw [Nat.mul_assoc]; omega
    calc
      _ ≤ (2*B*m*D*z)^2 := size
      _ ≤ (128*(2*k-1)*D*z)^2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb)) _
      _ = (128*D)^2*(2*k-1)^2*z^2 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hD)
        (Nat.pow_le_pow_right hz (by decide))

theorem price_at_width {B₀ : ℕ} (ha : 2 ≤ a) (hN : 0 < N)
    (hC : a*(160*G*B₀^2) ≤ C) (hD : 160*a*G ≤ D^2) (hz : 1 ≤ z)
    (fit : Scale.Fits G B m N h) (hh : 3 ≤ h)
    (hk : k ≤ 20 * (h+B*m)) (hr : r*h ≤ k) (hzero : k ≤ 128*h → r = 0)
    (fixed : s = 1 → B = B₀) (small : B = B₀ ∨ (B*m*D*z)^2 ≤ N*s) :
    (s = 1 → r*N ≤ C*m^2) ∧ (C*m^2 ≤ N*s → a*r ≤ s) := by
  have hp := Scale.price fit hh hk hr hzero
  constructor
  · intro hs
    rw [fixed hs] at hp
    exact hp.trans (Nat.mul_le_mul_right _
      ((Nat.le_mul_of_pos_left _ (show 0 < a by omega)).trans hC))
  · intro hs
    apply Nat.le_of_mul_le_mul_right _ hN
    rw [Nat.mul_assoc,Nat.mul_comm s N]
    have hb := Nat.mul_le_mul_left a hp
    rcases small with he | he
    · rw [he,← Nat.mul_assoc a (160*G*B₀^2)] at hb
      exact hb.trans ((Nat.mul_le_mul_right _ hC).trans hs)
    · calc
        _ ≤ a*(160*G*B^2*m^2) := hb
        _ = 160*a*G*(B*m)^2 := by ring
        _ ≤ D^2*(B*m)^2 := Nat.mul_le_mul_right _ hD
        _ = (B*m*D)^2 := by ring
        _ ≤ (B*m*D*z)^2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hz) _
        _ ≤ _ := he

#print axioms free_fraction
#print axioms width_size
#print axioms price_at_width

end Cut.Count
