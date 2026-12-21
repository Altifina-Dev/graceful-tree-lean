import Cut.PickRounding
import Cut.PickClockTrim

/-!
Choose all constants independently of the object set, row set,
and menus. Only the number of trials grows with the instance.
-/

namespace Cut.Pick.Table

noncomputable section

def capRate (τ : ℝ) (b : ℕ) := (τ^2)⁻¹ ^ b

structure Scale (b d k n : ℕ) (A ε η : ℝ) where
  L : ℕ
  M : ℕ
  stop : ℕ
  τ : ℝ
  δ : ℝ
  U : ℝ
  C : ℝ
  eq : C = capRate τ b
  t0 : 0 < τ
  t1 : τ < 1
  d0 : 0 ≤ δ
  d1 : δ ≤ 1
  u0 : 0 ≤ U
  pos : 0 < L*M
  time : stop ≤ L*M
  cut : (stop : ℝ) = (1-τ)*((L*M : ℕ) : ℝ)
  budget : C*n ≤ ((L*M : ℕ) : ℝ)
  wide : 3*(C*3^b+1) ≤ (L : ℝ)
  tiny : C*d*η+1/((L*M : ℕ) : ℝ) ≤ δ^(2^L : ℕ)
  rate : C*A*(δ*2^b) ≤ ε
  tail : τ*A ≤ ε
  size : 1 ≤ (n : ℝ)
  len : (n : ℝ) ≤ U*n
  steps : (stop:ℝ) ≤ U*n
  big : concThreshold U (menuJump b d C A) 1 k ε ≤ n
  big' : concThreshold U (jump b C A) 1 k ε ≤ n

theorem scales (b d k : ℕ) (A ε : ℝ) (ha : 0 ≤ A) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Nonempty (Scale b d k n A ε η) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (1+A/ε)
  have qt : (1:ℝ) < q := by linarith only [hq,div_nonneg ha he.le]
  have qp : (0:ℝ) < q := by linarith
  have two : 1 < q := by exact_mod_cast qt
  let τ := (q:ℝ)⁻¹
  have t0 : 0 < τ := by unfold τ; positivity
  have t1 : τ < 1 := (inv_lt_one₀ qp).mpr qt
  have tail : τ*A ≤ ε := by
    rw [show τ*A = A/q by unfold τ; rw [div_eq_inv_mul]]
    apply (div_le_iff₀ qp).mpr
    linarith only [(div_lt_iff₀ he).mp (show A/ε < q by linarith)]
  let C := capRate τ b
  have cp : 0 ≤ C := by unfold C capRate; positivity
  obtain ⟨L,hl⟩ := exists_nat_gt (3*(C*3^b+1)+C)
  have wide : 3*(C*3^b+1) ≤ (L : ℝ) := by linarith
  have large : C ≤ (L : ℝ) := by linarith only [hl,show 0 ≤ C*3^b by positivity]
  have lp : 0 < (L : ℝ) := by linarith only [wide,show 0 ≤ C*3^b by positivity]
  have lp' : 0 < L := by exact_mod_cast lp
  let U := (L : ℝ)*q
  have u1 : 1 ≤ U := one_le_mul_of_one_le_of_one_le (by exact_mod_cast lp') qt.le
  let δ := min 1 (ε/(C*A*2^b+1))
  have dp : 0 < δ := by unfold δ; positivity
  have d1 : δ ≤ 1 := min_le_left _ _
  have rate : C*A*(δ*2^b) ≤ ε := by
    have eq := (le_div_iff₀ (show 0 < C*A*2^b+1 by positivity)).mp
      (show δ ≤ ε/(C*A*2^b+1) from min_le_right _ _)
    linarith only [eq,dp]
  let w := δ^(2^L : ℕ)/2
  have wp : 0 < w := by unfold w; positivity
  let η := w/(C*d+1)
  have ep : 0 < η := by unfold η; positivity
  have small : C*d*η ≤ w := by
    have eq : η*(C*d+1) = w := div_mul_cancel₀ _ (by positivity)
    linarith only [eq,ep]
  let B := concThreshold U (menuJump b d C A) 1 k ε
  let B' := concThreshold U (jump b C A) 1 k ε
  obtain ⟨n₀,h₀⟩ := exists_nat_gt (max (max B B') (max 1 (1/w)))
  refine ⟨η,ep,n₀,?_⟩
  intro n hn
  obtain ⟨ab,h⟩ := max_le_iff.mp
    (h₀.le.trans (show (n₀ : ℝ) ≤ n by exact_mod_cast hn))
  obtain ⟨np,nw⟩ := max_le_iff.mp h
  have np' : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  let m := L*(q*n)
  let s := L*((q-1)*n)
  have st : s ≤ m := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have mm : (m:ℝ) = U*n := by unfold m U; push_cast; ring
  have fit : (n : ℝ) ≤ m := by rw [mm]; exact le_mul_of_one_le_left (by positivity) u1
  have cut : (s:ℝ) = (1-τ)*(m:ℝ) := by
    unfold s τ
    rw [mm,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub two.le,Nat.cast_one]
    unfold U
    field_simp
  have stiff : 1/(m:ℝ) ≤ w := by
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (np.trans fit)),mul_comm]
    exact (div_le_iff₀ wp).mp (nw.trans fit)
  have upper : C ≤ U := large.trans (le_mul_of_one_le_right lp.le qt.le)
  exact ⟨⟨L,q*n,s,τ,δ,U,C,rfl,t0,t1,dp.le,d1,zero_le_one.trans u1,
    Nat.mul_pos lp' (Nat.mul_pos (by omega) np'),st,cut,
    (mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg n)).trans_eq mm.symm,wide,
    (add_le_add small stiff).trans_eq (by unfold w; ring),rate,tail,np,
    fit.trans_eq mm,(Nat.cast_le.mpr st).trans_eq mm,
    (max_le_iff.mp ab).1,(max_le_iff.mp ab).2⟩⟩

end
end Cut.Pick.Table
