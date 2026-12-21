import Cut.Scale
import Mathlib.Data.Nat.Sqrt

/-!
Select the grid before the height. The enlarged grid is used only
when its squared size, including a logarithmic factor and a fixed
constant, fits in the target Ns. As s ≤ 3m, this also pays for
a height at least proportional to B times the logarithmic factor.
-/

namespace Cut.Count

variable {N s B₀ B m D z G J : ℕ}

theorem select_grid (hB : 0 < B₀) (hm : 0 < m) (hD : 0 < D) (hz : 1 ≤ z) :
    ∃ B, B₀ ≤ B ∧ (s = 1 → B = B₀) ∧ (B = B₀ ∨ (B*m*D*z)^2 ≤ N*s) ∧
      (s = 1 ∨ N*s ≤ (2*B*m*D*z)^2) := by
  by_cases hs : s = 1
  · exact ⟨B₀,le_rfl,fun _ => rfl,Or.inl rfl,Or.inl hs⟩
  let d := m*D*z
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos hm hD) hz
  let b := Nat.sqrt (N*s) / d
  let B := max B₀ b
  have lo : B₀ ≤ B := le_max_left ..
  have hi : b ≤ B := le_max_right ..
  refine ⟨B,lo,fun h => (hs h).elim,?_,Or.inr ?_⟩
  · rcases max_choice B₀ b with he | he
    · exact Or.inl he
    · right
      have hb : b*d ≤ Nat.sqrt (N*s) := Nat.div_mul_le_self _ _
      rw [show B = b from he,show b*m*D*z = b*d by unfold d; ring]
      exact Nat.le_sqrt'.mp hb
  · have hb : Nat.sqrt (N*s) < d*(b+1) := Nat.lt_mul_div_succ _ hd
    apply (Nat.lt_succ_sqrt' _).le.trans
    apply Nat.pow_le_pow_left
    calc
      _ ≤ d*(b+1) := hb
      _ ≤ d*(2*B) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*B*m*D*z := by unfold d; ring

theorem enlarged_budget (hm : 0 < m) (hs : s ≤ 3*m) (hz : 1 ≤ z)
    (hD : 3*G*(J+1)^2 ≤ D^2) (small : (B*m*D*z)^2 ≤ N*s) :
    G * ((J*B*z)*(J*B*z+B)) * m ≤ N := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3*m by omega)
  have he : J*B*z+B ≤ (J+1)*B*z := by
    have := Nat.le_mul_of_pos_right B hz
    rw [Nat.succ_mul,Nat.add_mul]
    omega
  calc
    _ ≤ G * (((J+1)*B*z)*((J+1)*B*z)) * m * (3*m) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul (by omega) he)))
    _ = 3*G*(J+1)^2 * (B*m*z)^2 := by ring
    _ ≤ D^2 * (B*m*z)^2 := Nat.mul_le_mul_right _ hD
    _ = (B*m*D*z)^2 := by ring
    _ ≤ N*s := small
    _ ≤ N*(3*m) := Nat.mul_le_mul_left _ hs

theorem select_height (hm : 0 < m) (hG : 0 < G) (hB : 0 < B₀)
    (hs : s ≤ 3*m) (hz : 1 ≤ z) (hD : 3*G*(J+1)^2 ≤ D^2)
    (hN : G*(J*(J+B₀))*m ≤ N) (lo : B₀ ≤ B)
    (small : B = B₀ ∨ (B*m*D*z)^2 ≤ N*s) :
    ∃ h, J ≤ h ∧ (B = B₀ ∨ J*B*z ≤ h) ∧ Scale.Fits G B m N h := by
  rcases small with he | he
  · subst B
    obtain ⟨h,hh,fit⟩ := Scale.choose hG hm hN
    exact ⟨h,hh,Or.inl rfl,fit⟩
  · obtain ⟨h,hh,fit⟩ := Scale.choose hG hm (enlarged_budget hm hs hz hD he)
    exact ⟨h,(Nat.le_mul_of_pos_right _ (hB.trans_le lo)).trans
      ((Nat.le_mul_of_pos_right _ hz).trans hh),Or.inr hh,fit⟩

#print axioms select_grid
#print axioms select_height

end Cut.Count
