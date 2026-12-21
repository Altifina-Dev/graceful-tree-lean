import Cut.MixCloseCounts
import Cut.MixMarkCertificate

/-!
Choose the ordinary error tolerance before the spacing of the
opening and the bound on the degrees in its two layers. Only the
smaller tolerance for the size of the layers depends on that bound.
-/

namespace Cut.MixClose
open G57 MixSupply Slice MixOpen MixRepair Finset
open MixMenu (Rates)
open scoped Classical
noncomputable section

def midLimit (d : ℕ) (ψ : ℝ) :=
  ψ^middleLoad d / (40*(16*(middleLoad d:ℝ)+1))

structure Accuracy {r : ℕ} (c : Rates (MixMark.width r)) (d : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  begin : 20*δ < c.ψ
  long : 2000*δ < c.ψ^4
  middle : δ ≤ midLimit d c.ψ
  edit : 60*δ ≤ MixMark.fraction r c.θ

variable {r d : ℕ} {c : Rates (MixMark.width r)} {ψ δ : ℝ}

theorem midLimit_pos (d : ℕ) (p : 0 < ψ) : 0 < midLimit d ψ := by
  unfold midLimit
  positivity

theorem midLimit_strict (p : 0 < ψ) (s : δ ≤ midLimit d ψ) :
    20*(16*(middleLoad d:ℝ)+1)*δ < ψ^middleLoad d := by
  have one := (le_div_iff₀ (by positivity : 0 < 40*(16*(middleLoad d:ℝ)+1))).mp s
  linarith only [one,pow_pos p (middleLoad d)]

theorem accuracy (c : Rates (MixMark.width r)) (d : ℕ) : ∃ δ, Accuracy c d δ := by
  let δ := min (min (c.ψ/40) (c.ψ^4/4000))
    (min (midLimit d c.ψ) (MixMark.fraction r c.θ/60))
  have p := c.pos
  have := midLimit_pos d p
  have := MixMark.fraction_pos r (p.trans_le c.order)
  have lower : 0 < δ := by unfold δ; positivity
  have a : δ ≤ c.ψ/40 := (min_le_left _ _).trans (min_le_left _ _)
  have b : δ ≤ c.ψ^4/4000 := (min_le_left _ _).trans (min_le_right _ _)
  have e : δ ≤ MixMark.fraction r c.θ/60 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨δ,lower,by linarith,by linarith,(min_le_right _ _).trans (min_le_left _ _),by linarith⟩

theorem enough_wins {n α ε : ℝ} {a s j k t : ℕ}
    (scale : 0 < n) (pos : 0 < j) (bound : (n:ℝ)*(a+1)*δ < α) (nonneg : 0 ≤ α)
    (size : (j:ℝ) ≤ n*k) (test : α*k ≤ (t:ℝ) + ε)
    (spent : (s:ℝ) ≤ a*(δ*j)) (error : ε ≤ δ*j) : s < t := by
  have le := mul_le_mul_of_nonneg_left size nonneg
  have room := mul_lt_mul_of_pos_right bound (Nat.cast_pos.mpr pos)
  have h : (n:ℝ)*(s:ℝ) < n*t := by
    linarith only [room,le,mul_le_mul_of_nonneg_left spent scale.le,
      mul_le_mul_of_nonneg_left error scale.le,mul_le_mul_of_nonneg_left test scale.le]
  exact_mod_cast (lt_of_mul_lt_mul_left h scale.le)

#print axioms accuracy
#print axioms enough_wins

end
end Cut.MixClose
