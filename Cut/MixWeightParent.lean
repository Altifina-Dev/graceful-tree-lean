import Cut.MixWeightBadCost
import Cut.MixWeightMoves

/-! A parent is lost from the pending count only when that parent
changes. The label test is arbitrary, so an initial interval pays
only for the fixed labels in that interval. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows
open MixMenu (prob)

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

def beforePending (w : W) (T : ℤ → Prop) (q : State V W path) :=
  mode q.raw w = true ∧ T (P.rawAt q (P.first w))

def afterPending (w : W) (T : ℤ → Prop) (z : Result V W) :=
  z.pending w = true ∧ T (z.label (P.first w))

def honestMarks (D : Reserve path) (T : ℤ → Prop) :=
  D.rows (fun u => MixMenu.hit (T u.a))

variable [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

theorem pending_before (w : W) (T : ℤ → Prop) :
    prob P.finalState (P.beforePending w T) =
      1/(Fintype.card W : ℝ) * honestMarks P.D T := by
  let f (z : Proposal V W path) := Outcome.pending (fun a => MixMenu.hit (T a)) (z.windows w)
  apply Eq.trans _ ((P.raw_test P.orderList f).trans (P.U.pending_one P.K w _))
  apply Pick.Law.avg_congr
  intro q _
  simp only [beforePending,f,mode,rawAt,first,P.U.value_slot]
  cases q.raw.windows w <;> simp [Outcome.pending,Outcome.atPos,Reserve.endAt,Reserve.first]

theorem pending_stays (w : W) (T : ℤ → Prop) :
    prob P.repaired (P.afterPending w T) ≤ prob P.finalState (P.beforePending w T) := by
  rw [repaired,Event.map]
  apply Event.mono
  intro q h m
  have t := P.pending_unchanged (q := q)
    (fun x hx => ((P.walk_support (l := P.orderList) h).2.1 x hx).2)
    m.1 (show retained (Reserve.first path) from Or.inl rfl)
  refine ⟨P.pending_raw m.1,?_⟩
  rw [first,← (P.unchanged h t).1]
  exact m.2

theorem pending_charge (w : W) (T : ℤ → Prop) (s : Finset ℤ)
    (incl : ∀ i ∈ P.fixed.labels, T i → i ∈ s) :
    prob P.finalState (P.beforePending w T) ≤
      prob P.repaired (P.afterPending w T) + P.budget s.card := by
  rw [repaired,Event.map]
  apply le_trans _ (add_le_add le_rfl (P.charge (P.first w) T s incl))
  apply Event.cover
  intro q h m
  by_cases b : P.first w ∈ q.changed
  · right
    exact ⟨(P.U.live_slot _ _ _).mpr (fun _ => Or.inl rfl),b,m.2⟩
  left
  change P.pending q w = true ∧ T (q.label (P.first w))
  rw [(P.unchanged h b).1]
  exact ⟨by simp [pending,b,m.1],m.2⟩

theorem pending_total_before (T : ℤ → Prop) :
    ∑ w, prob P.finalState (P.beforePending w T) = honestMarks P.D T := by
  simp only [P.pending_before,sum_const,card_univ,nsmul_eq_mul]
  have h : (0 : ℝ) < Fintype.card W := by exact_mod_cast P.K.many
  field_simp

theorem pending_mark (j : ℤ) :
    ∑ w, prob P.repaired (P.pendingEvent w j) ≤ P.D.mark j := by
  let T (a : ℤ) := a = j
  have t := sum_le_sum (s := (univ : Finset W)) (fun w _ => P.pending_stays w T)
  rw [P.pending_total_before T] at t
  simpa only [honestMarks,Reserve.mark,hit_eq] using t

theorem pending_lower (T : ℤ → Prop) (s : Finset ℤ)
    (incl : ∀ i ∈ P.fixed.labels, T i → i ∈ s) :
    honestMarks P.D T - Fintype.card W * P.budget s.card ≤
      ∑ w, prob P.repaired (P.afterPending w T) := by
  have t := sum_le_sum (s := (univ : Finset W)) (fun w _ => P.pending_charge w T s incl)
  rw [P.pending_total_before,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at t
  exact sub_le_iff_le_add.mpr t

#print axioms pending_mark
#print axioms pending_lower
end Plan

end Cut.MixWeight
