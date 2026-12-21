import Cut.MixWeightTrim

/-! The scores that are tallied after the extra restrictions.
For numerical prefixes only the first j entries in the requisite
order are counted. The ordinary component order counts every
mobile vertex, including eventual pending omissions. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def orderScore (i : C) (_ : Result V W) := (P.block i).card
def volumeScore : C → Result V W → ℕ := score P.windows (fun w z => z.pending w = true)
def parentScore (j : ℕ) :=
  score P.windows (fun w => P.afterPending w (fun x => path = false ∧ x < j))
def highScore (j : ℕ) := score P.arcs (P.newHigh j)

variable {P} {u k : ℕ} {ε c : ℝ} (keep : C → Result V W → Prop)
variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

namespace Accurate
variable (h : P.Accurate ε u k c)
include h

theorem order_full :
    (Fintype.card V : ℝ) ≤ retain ε * P.fullSum P.orderScore + 21000*(ε*Fintype.card V) := by
  let a := fun x : V => fun _ : Result V W => True
  have eq : P.orderScore = score P.block a := by
    funext i z
    simp [orderScore,score,a]
  rw [eq,P.full_owner P.block a univ P.L.comp (by simp [P.mem_block])]
  have t := sum_le_sum (s := (univ : Finset V))
    (fun x _ => h.scaled_unit (P.L.comp x))
  rw [sum_add_distrib,← mul_sum,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    mul_one] at t
  simp only [weight,a,MixMenu.hit_true trivial,mul_one]
  linarith only [t]

theorem order_kept :
    (Fintype.card V : ℝ) ≤ P.valueSum (retain ε) keep P.orderScore +
      k*P.deleted keep + 21000*(ε*Fintype.card V) :=
  h.order_full.trans (add_le_add (P.trimmed (retain_le h.pos.le) keep P.orderScore
    (fun i _ => (h.size i).1)) le_rfl)

theorem volume_kept (marks : ∀ a, P.D.mark a ≤ 1) :
    P.D.total ≤ P.valueSum (retain ε) keep P.volumeScore +
      k*P.deleted keep + 21000*(ε*P.d.H) := by
  apply le_trans _ (add_le_add (P.trimmed (retain_le h.pos.le) keep P.volumeScore
    (score_bound _ _ (fun i => (P.windows_size i).trans (h.size i).1))) le_rfl)
  rw [volumeScore,P.full_owner _ _ univ (fun w => P.L.comp (P.first w)) (by simp [P.mem_windows])]
  exact h.scaled_volume marks

theorem parent_kept (marks : ∀ a, P.D.mark a ≤ 1) {j : ℕ} (a : u ≤ j) :
    honestMarks P.D (fun x => path = false ∧ x < j) ≤ P.valueSum (retain ε) keep (P.parentScore j) +
      k*P.deleted keep + 21000*(ε*j) := by
  apply le_trans _ (add_le_add (P.trimmed (retain_le h.pos.le) keep (P.parentScore j)
    (score_bound _ _ (fun i => (P.windows_size i).trans (h.size i).1))) le_rfl)
  rw [parentScore,P.full_owner _ _ univ (fun w => P.L.comp (P.first w)) (by simp [P.mem_windows])]
  exact h.scaled_parent marks a

theorem high_kept {j : ℕ} (a : u ≤ j) (hi : 4*(P.d.H-1) < 5*(P.d.H-j)) :
    (j : ℝ) ≤ P.valueSum (retain ε) keep (P.highScore j) +
      k*P.deleted keep + 21000*(ε*j) := by
  apply le_trans _ (add_le_add (P.trimmed (retain_le h.pos.le) keep (P.highScore j)
    (score_bound _ _ (fun i => (h.size i).2))) le_rfl)
  rw [highScore,P.full_owner _ _ P.s (fun g => P.L.comp g.left) (by simp [P.mem_arcs])]
  exact h.scaled_high a hi

#print axioms order_kept
#print axioms volume_kept
#print axioms parent_kept
#print axioms high_kept
end Accurate
end Plan

end Cut.MixWeight
