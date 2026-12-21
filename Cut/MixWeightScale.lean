import Cut.MixWeightHeadMarks

/-! Scale by the same factor for every outcome. The displayed
deficit covers the internal screen, the changed labels and edges,
the offset error and the common scaling. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


def retain (ε : ℝ) := 1-20000*ε

theorem retain_le {ε : ℝ} (p : 0 ≤ ε) : retain ε ≤ 1 :=
  sub_le_self _ (by positivity)

theorem retain_nonneg {ε : ℝ} (p : 30000*ε ≤ 1) : 0 ≤ retain ε := by
  unfold retain
  linarith

theorem retain_score {ε x y z : ℝ} (p : 0 < ε) (t : 30000*ε ≤ 1)
    (room : x ≤ z) (nn : 0 ≤ z) (good : x - 556*(ε*z) ≤ y) :
    x ≤ retain ε * y + 21000*(ε*z) := by
  have sm := mul_le_mul_of_nonneg_left room (by positivity : 0 ≤ 20000*ε)
  have cut := mul_le_mul_of_nonneg_left good (retain_nonneg t)
  have lo : 0 ≤ ε*z := by positivity
  have hi := mul_le_of_le_one_left lo (retain_le p.le)
  unfold retain at cut hi ⊢
  linarith only [sm,cut,lo,hi]

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable {P : Plan V J C W path} {ε c : ℝ} {u k : ℕ}

namespace Precision
variable (h : P.Precision ε u)
include h

theorem affordable :
    Fintype.card V/(P.d.H : ℝ) + Fintype.card V*P.increase ≤ 1+(1-retain ε)/2 ∧
    P.d.upper P.ω + P.s.card*(4*P.increase) ≤ 1+(1-retain ε)/2 := by
  rw [show (1-retain ε)/2 = 10000*ε by unfold retain; ring]
  exact ⟨h.label_cap,h.length_cap⟩

end Precision

namespace Accurate
variable (h : P.Accurate ε u k c)
include h
variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem scaled_unit (i : C) :
    1 ≤ retain ε * (∑ z ∈ P.rows i, P.repaired.mass z) + 21000*ε := by
  simpa only [mul_one] using retain_score h.pos h.tiny (le_refl (1 : ℝ)) zero_le_one
    (le_trans (by linarith only [h.pos]) (h.unit i))

theorem scaled_volume (marks : ∀ a, P.D.mark a ≤ 1) :
    P.D.total ≤ retain ε *
      (∑ w, P.weight (P.L.comp (P.first w)) (fun z => z.pending w = true)) + 21000*(ε*P.d.H) := by
  apply retain_score h.pos h.tiny (Reserve.total_cap P.K.valid marks P.d.h.le) P.Hpos.le
  exact le_trans (by linarith only [mul_pos h.pos P.Hpos]) h.volume

theorem scaled_parent (marks : ∀ a, P.D.mark a ≤ 1) {j : ℕ} (a : u ≤ j) :
    honestMarks P.D (fun x => path = false ∧ x < j) ≤ retain ε *
      (∑ w, P.weight (P.L.comp (P.first w))
        (P.afterPending w (fun x => path = false ∧ x < j))) + 21000*(ε*j) := by
  have t := Reserve.mark_cap P.K.valid marks (fun x => path = false ∧ x < j)
    (Int.natCast_nonneg j) (fun _ _ m => m.2)
  rw [Int.cast_natCast] at t
  apply retain_score h.pos h.tiny t (Nat.cast_nonneg _)
  exact le_trans (by linarith only [mul_nonneg h.pos.le (Nat.cast_nonneg j)]) (h.parent a)

theorem scaled_high {j : ℕ} (a : u ≤ j) (hi : 4*(P.d.H-1) < 5*(P.d.H-j)) :
    (j : ℝ) ≤ retain ε * (∑ g ∈ P.s, P.weight (P.L.comp g.left) (P.newHigh j g)) +
      21000*(ε*j) :=
  retain_score h.pos h.tiny le_rfl (Nat.cast_nonneg _) (h.high a hi)

#print axioms scaled_unit
#print axioms scaled_volume
#print axioms scaled_parent
#print axioms scaled_high
end Accurate
end Plan

end Cut.MixWeight
