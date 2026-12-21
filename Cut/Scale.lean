import Cut.Indexed
import Mathlib.Tactic.Linarith

/-! The integer scale from Section 5, with gamma = 1/G. The construction
bounds in this file are explicit hypotheses, including the zero-error branch. -/

namespace Cut.Scale
open G57

def cost (G B m h : ℕ) := G * (h * (h + B*m))

structure Fits (G B m N h : ℕ) : Prop where
  lower : cost G B m h ≤ N
  upper : N < cost G B m (h+1)

theorem choose {G B m N H : ℕ} (hG : 0 < G) (hm : 0 < m)
    (hN : G * (H * (H+B)) * m ≤ N) :
    ∃ h, H ≤ h ∧ Fits G B m N h := by
  have hh : cost G B m H ≤ N := by
    calc
      _ ≤ G * (H * (H*m + B*m)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.le_mul_of_pos_right _ hm) _))
      _ = G * (H * (H+B)) * m := by ring
      _ ≤ N := hN
  have existsHi : ∃ t, N < cost G B m (H+t+1) := by
    refine ⟨N, ?_⟩
    unfold cost
    have := Nat.le_mul_of_pos_right (H+N+1) (show 0 < H+N+1+B*m by omega)
    have := Nat.le_mul_of_pos_left ((H+N+1)*(H+N+1+B*m)) hG
    omega
  let t := Nat.find existsHi
  refine ⟨H+t, by omega, ?_, Nat.find_spec existsHi⟩
  by_cases hz : t = 0
  · simpa [hz] using hh
  have hmin := Nat.find_min existsHi (m := t-1) (by change t-1 < t; omega)
  rw [show H+(t-1)+1 = H+t by omega] at hmin
  exact le_of_not_gt hmin

theorem upper_twice {G B m N h : ℕ} (hf : Fits G B m N h) (hh : 3 ≤ h) :
    N ≤ 2 * G * (h * (h+B*m)) := by
  have hm : (h+1)*(h+1+B*m) ≤ 2*(h*(h+B*m)) := by
    nlinarith [Nat.mul_le_mul_right (h + B*m) hh]
  have h1 := Nat.mul_le_mul_left G hm
  rw [← mul_assoc G 2, mul_comm G 2] at h1
  exact hf.upper.le.trans h1

theorem has_long_chain {G B m N h K : ℕ} (hf : Fits G B m N h) (hK : K ≤ G*B)
    (a : Fin m → ℕ) (ha : ∑ i, a i = N) (hm : 0 < m) :
    ∃ i, K*h ≤ a i := by
  by_contra ht
  have hs : ∑ i, a i < ∑ _i : Fin m, K*h := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨0,hm⟩,Finset.mem_univ _⟩
    · exact fun i _ => lt_of_not_ge (fun he => ht ⟨i,he⟩)
  simp only [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hs
  have hle : m * (K*h) ≤ N := by
    calc
      _ ≤ m * (G*B*h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK)
      _ = G * (h * (B*m)) := by ring
      _ ≤ cost G B m h := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ ≤ N := hf.lower
  exact hs.not_ge hle

theorem price {G B m N h k r : ℕ} (hf : Fits G B m N h) (hh : 3 ≤ h)
    (hk : k ≤ 20 * (h+B*m)) (hr : r*h ≤ k) (hz : k ≤ 128*h → r = 0) :
    r * N ≤ 160 * G * B^2 * m^2 := by
  by_cases he : k ≤ 128*h
  · simp [hz he]
  have hu : h + B*m ≤ 2*(B*m) := by omega
  calc
    _ ≤ r * (2 * G * (h * (h+B*m))) := Nat.mul_le_mul_left _ (upper_twice hf hh)
    _ = 2 * G * ((r*h) * (h+B*m)) := by ring
    _ ≤ 2 * G * ((20*(2*(B*m))) * (2*(B*m))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hu)
    _ = _ := by ring

end Cut.Scale

#print axioms Cut.Scale.choose
#print axioms Cut.Scale.has_long_chain
#print axioms Cut.Scale.price
