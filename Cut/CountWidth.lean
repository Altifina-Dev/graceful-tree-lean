import Cut.CountWidthChoose
import Cut.CountWidthBounds
import Mathlib.Data.Nat.Log

/-!
Choose a grid and a height for a target s between 1 and 3m.
For the fixed-grid bound use s = 1. For the sharper bound, the
squared width is at least Ns up to a constant and a power of the
logarithm, while at least (1-1/a)N positions lie in free passes.
The same choices supply the exception estimates in both regimes.
-/

namespace Cut.Count

theorem width (a G B₀ H M P : ℕ) (ha : 2 ≤ a) (hG : 10^7*a ≤ G) (hB : 0 < B₀) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {N m s : ℕ}, 0 < m → 1 ≤ s → s ≤ 3*m → C*m ≤ N →
      ∃ B h : ℕ, B₀ ≤ B ∧ H ≤ h ∧ (B = B₀ ∨ M * B * (Nat.log 2 N + 1) ≤ h) ∧
        Scale.Fits G B m N h ∧ ∀ k r : ℕ, k ≤ 20 * (h+B*m) → h+B*m ≤ 64*k →
        r*h ≤ k → (k ≤ 128*h → r = 0) →
        H ≤ k ∧ 2*r < k ∧ N*s ≤ C * (2*k-1)^2 * (Nat.log 2 N + 1)^4 ∧
        (s = 1 → r*N ≤ C*m^2) ∧ (C*m^2 ≤ N*s → a*r ≤ s) ∧
        ∀ t R : ℕ, 128*R ≤ h+128 →
          N+1 ≤ 12000*(h*(h+B*m)) + (2*k-1)*(8*R+4*P+2*t) →
          (a-1)*N ≤ a*((2*k-1)*(2*t)) := by
  let J := 64*H + M + 4*P + 8
  let D := 3*G*(J+1)^2 + 160*a*G + 1
  let C := G*(J*(J+B₀)) + 8192*G + (128*D)^2 + a*(160*G*B₀^2) + 1
  have g : 0 < G := by omega
  have d : 0 < D := by unfold D; omega
  have d' : D ≤ D^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ d
  have db : 3*G*(J+1)^2 ≤ D^2 := le_trans (by unfold D; omega) d'
  have dp : 160*a*G ≤ D^2 := le_trans (by unfold D; omega) d'
  have c : 1 ≤ C := by unfold C; omega
  refine ⟨C,c,?_⟩
  intro N m s hm _ hs hN
  let z := Nat.log 2 N + 1
  have hz : 1 ≤ z := Nat.succ_pos _
  obtain ⟨B,lo,fixed,small,size⟩ := select_grid (s := s) (N := N) hB hm d hz
  have bound : G*(J*(J+B₀))*m ≤ N :=
    (Nat.mul_le_mul_right _ (show G*(J*(J+B₀)) ≤ C by unfold C; omega)).trans hN
  obtain ⟨h,hh,budget,fit⟩ := select_height hm g hB hs hz db bound lo small
  unfold J at hh budget
  refine ⟨B,h,lo,by omega,?_,fit,?_⟩
  · exact budget.imp_right (fun hb => (Nat.mul_le_mul_right z
      (Nat.mul_le_mul_right B (by omega))).trans hb)
  intro k r hk hw hr hzero
  have hpos : 0 < N := (Nat.mul_pos c hm).trans_le hN
  have hp := price_at_width ha hpos (C := C) (by unfold C; omega) dp hz fit
    (by omega) hk hr hzero fixed small
  refine ⟨by omega,?_,?_,hp.1,hp.2,free_fraction hG (by omega) fit hk⟩
  · have := (Nat.mul_le_mul_left r (show 3 ≤ h by omega)).trans hr
    omega
  · exact width_size (by unfold C; omega) (by unfold C; omega) hz fit (by omega) hw size

#print axioms width

end Cut.Count
