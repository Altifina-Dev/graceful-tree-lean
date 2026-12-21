import Cut.WidthProfile

/-!
Scalar bounds for direct and reserved steps in the outer opening.
The upper boundary of the reserved range depends only on the common
scale and the two size parameters h and B.
-/

namespace Cut.Join.Grid.Width

open Finset G57 Opening.Prepare

variable {m K J B E h g N W Q t : ℕ} {p : SkeletonShape m} {L : ChainLengths m}
    {I : Initial L p K J B E h g N} {s : Bool}
    (d : I.Placement W Q)
variable {n R b : ℕ}


def upper (h B m : ℕ) := 100000000*B*B*(h+B*m)/h

include d in
theorem outer_depth : 100*I.k ≤ I.top ∧ I.top ≤ I.finalRank false := by
  have hh := d.parameters.bands.large_height
  have hb : 2000 ≤ B := by
    have := d.parameters.bands.large_unit
    have := d.parameters.bands.large
    omega
  refine ⟨?_,on_time false⟩
  change _ ≤ h*h+h+2+I.shift+32*(B*B)*m
  linarith only [I.upper,Nat.mul_le_mul_right h hh,Nat.mul_le_mul_left (B*m) hb,
    Nat.zero_le h,Nat.zero_le I.shift,Nat.zero_le (B*B*m)]

include d in
theorem high_spread (low : 2*(h*h) ≤ I.top) : I.top ≤ 128*(B*B)*m := by
  change 2*(h*h) ≤ I.origin+32*(B*B)*m at low
  change I.origin+32*(B*B)*m ≤ _
  linarith only [origin_bound d,low]

include d in
theorem outer_late_many (low : I.top ≤ t) (high : t ≤ I.finalRank false)
    (c : Conditions J B h W Q n R) : I.k ≤ 2*ht d false t :=
  (late_size d c (s := false) low high).2.1

variable (c : Conditions J B h W Q n R)
include c

include d in
theorem initial_depth : 2*h ≤ 3*I.k := by
  let Δ := imbalance I.side I.color I.parent false
  obtain ⟨hl,hu⟩ := imbalance_bound I.side I.color I.parent false
  have he := (scarce d c).2.1
  have h₁ : |Δ| ≤ (I.k:ℤ) := abs_le.mpr (by unfold Δ; omega)
  have h₂ : |Δ-1| ≤ (I.k:ℤ) := abs_le.mpr (by unfold Δ; omega)
  have h₃ : Δ*(Δ-1) ≤ (I.k:ℤ)*I.k := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (Int.natCast_nonneg _)
  have h₄ := I.outer
  rw [moment_formula I.roots I.selected.toDivision _ _ I.spaced] at h₄
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul] at h₄
  apply Nat.mul_self_le_mul_self_iff.mp
  have hh : (2*(h:ℤ))*(2*h) ≤ (3*(I.k:ℤ))*(3*I.k) := by
    unfold Δ at h₃
    linarith only [h₄,h₃,Int.natCast_nonneg h,Int.natCast_nonneg I.shift,
      Int.natCast_nonneg I.k,mul_self_nonneg (I.k:ℤ),Int.natCast_nonneg
        (∑ x ∈ half I.side false, span I.parent (move I.z I.v (B*B) I.δ) x)]
  exact_mod_cast hh

theorem outer_late_floor (low : I.top ≤ t) (high : t ≤ I.finalRank false) :
    h ≤ 2*ht d false t := by
  have lo : Late I false t := low
  have hk := (scarce d c).2.1
  have hh : 16*↑((2:ℕ)*2)*|square d false t - (I.k:ℤ)*I.k| ≤ (I.k:ℤ)*I.k := by
    apply le_trans (mul_le_mul_of_nonneg_left (ready_late d lo high) (by positivity))
    have hj : 1000000000*J ≤ B := by
      exact (Nat.mul_le_mul_right J (Nat.le_mul_of_pos_right _ (Nat.mul_pos c.pos c.pos))).trans
        (tuning d c).1
    have e : 16*(2*2)*(1024*(m*scale J h B m)) ≤ I.k*I.k := by
      have hm : 16*(2*2)*(1024*m*J)*64 ≤ I.k := by
        linarith only [Nat.mul_le_mul_right m hj,I.lower,Nat.zero_le h,Nat.zero_le (m*J)]
      unfold scale
      linarith only [Nat.mul_le_mul_right I.k hm,Nat.mul_le_mul_left (16*(2*2)*(1024*m*J)) I.lower]
    exact_mod_cast e
  have h₁ := (late_root (n := 2) (by decide) (by omega) hh).2.2.2.1
  unfold Schedule.unit at h₁
  have := initial_depth d c
  unfold ht
  omega

theorem outer_direct (low : h*h ≤ t) (high : t ≤ I.finalRank false) :
    let w := ht d false t
    (t < 2*(h*h) → h ≤ 2*w) ∧
    (2*(h*h) ≤ t → upper h B m < t → t ≤ I.top → I.top ≤ h*w) ∧
    (I.top ≤ t → I.k ≤ 2*w) := by
  refine ⟨?_,?_,fun a => outer_late_many d a high c⟩
  · intro _
    by_cases small : t ≤ I.top
    · exact (early_size d c low small).2.1
    have := outer_late_floor d c (show I.top ≤ t by omega) high
    exact this
  · intro above bound early
    obtain ⟨ratio,span⟩ := high_outer d c above early
    have hb : 0 < B := by
      have := d.parameters.bands.large_unit
      have := d.parameters.bands.large
      omega
    have hh := d.parameters.bands.large_height
    rw [upper,Nat.div_lt_iff_lt_mul (by omega)] at bound
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16384*B by positivity)
    linarith only [bound,Nat.mul_le_mul_right h ratio,Nat.mul_le_mul_left (16384*B) span,
      Nat.zero_le (B*B*(h+B*m))]

variable (big : 10000000000000000*(B*B)*(n*n) ≤ h)
include big

theorem reserve_upper :
    1000000*(n*n)*upper h B m ≤ h+B*m := by
  have hh : 0 < h := by
    have := c.room
    have hn := c.pos
    have hp := Nat.mul_pos hn hn
    linarith only [this,hp,Nat.zero_le R]
  apply Nat.le_of_mul_le_mul_left _ hh
  have hu : h*upper h B m ≤ 100000000*B*B*(h+B*m) := Nat.mul_div_le _ _
  linarith only [Nat.mul_le_mul_left (1000000*(n*n)) hu,Nat.mul_le_mul_right (h+B*m) big,
    Nat.zero_le ((B*B)*(n*n)*(h+B*m))]

include d in
theorem outer_end :
    let z := I.k - I.components false
    100*z ≤ I.finalRank false ∧ 10000 ≤ z ∧ 1000*upper h B m ≤ z ∧
    (2*(h*h) ≤ I.top → 100*I.top ≤ I.finalRank false) := by
  have h₁ := (scarce d c).2.1
  have h₂ := few_tips I false
  have h₃ := (outer_depth d).1.trans (outer_depth d).2
  have h₄ : 1000000*upper h B m ≤ 64*I.k := by
    have a := Nat.le_mul_of_pos_right 1000000 (Nat.mul_pos c.pos c.pos)
    exact (Nat.mul_le_mul_right _ a).trans ((reserve_upper (m := m) c big).trans I.lower)
  refine ⟨by omega,by omega,by omega,?_⟩
  intro low
  have hb : 12800*(B*B) ≤ h :=
    (Nat.mul_le_mul_right _ (by decide : 12800 ≤ 10000000000000000)).trans
      ((Nat.le_mul_of_pos_right _ (Nat.mul_pos c.pos c.pos)).trans big)
  have he : h*m ≤ ((h+2)*K+1)*(E*m) :=
    Nat.mul_le_mul ((Nat.le_add_right h 2).trans
      ((Nat.le_mul_of_pos_right _ d.parameters.start).trans (Nat.le_add_right _ _)))
      (Nat.le_mul_of_pos_left _ d.parameters.bands.pos)
  have hf : h*m ≤ I.finalRank false :=
    he.trans (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
  linarith only [high_spread d low,hf,Nat.mul_le_mul_right m hb]

#print axioms outer_direct
#print axioms outer_end

end Cut.Join.Grid.Width
