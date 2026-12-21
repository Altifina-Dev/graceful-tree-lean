import Cut.MixWeightChosen
import Cut.MixWeightRawAtoms

/-! Simultaneous weight estimates without a supplied assignment of
active windows. Each active pending index records the first anchor
coordinate. Complete positions and outside labels have one index
apiece. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

variable {V J C W : Type*} {L : Layout V J C} {path : Bool} {d : Draw} {D : Reserve path}

structure Rate (d : Draw) (D : Reserve path) (n : ℕ) (c : ℝ) : Prop where
  pos : 1 ≤ c
  tuple : 3/2*(1/(d.H : ℝ)) ≤ c/d.H
  pending : ∀ a, 3/(n : ℝ)*D.mark a ≤ c/d.H
  noise : 1/span d.R ≤ c/d.H

namespace Windows
variable (U : Windows L path W)
variable [Fintype W] [DecidableEq W] (K : Correction d D (Fintype.card W))
variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
variable {c : ℝ}

theorem specified (b : Rate d D (Fintype.card W) c)
    (s : Finset (Index V W path)) (f : Index V W path → ℤ) :
    MixMenu.prob (U.proposals K)
      (fun z => ∀ i ∈ s, Index.active z i ∧ z.read i = f i) ≤ (c/d.H)^s.card := by
  let P := Index.chosen s
  have bound := U.joint_bound K (P.set f) (P.set_good (Index.chosen_good s) f)
    b.tuple b.pending b.noise
  by_cases ok : Index.Compatible s
  · have eq : P.dom = s := Index.chosen_dom s ok
    rw [P.set_size,← P.dom_size,eq] at bound
    apply le_trans _ bound
    apply Pick.Law.avg_mono
    intro z _
    by_cases hz : ∀ i ∈ s, Index.active z i ∧ z.read i = f i
    · rw [MixMenu.hit_true hz]
      exact (P.realizes z f (Index.chosen_active s (fun i hi => (hz i hi).1))
        (fun i hi => (hz i (eq ▸ hi)).2)).ge
    rw [MixMenu.hit_false hz]
    exact Pattern.nonneg _ _
  have g : 0 < c := by linarith [b.pos]
  have h := d.h
  apply Pick.Law.avg_le
  intro z _
  have n : ¬ (∀ i ∈ s, Index.active z i ∧ z.read i = f i) :=
    fun m => ok (Index.compatible s (z := z) (fun i hi => (m i hi).1))
  rw [MixMenu.hit_false n]
  positivity

theorem two_numbers (b : Rate d D (Fintype.card W) c)
    (p q : Pin (Index V W path)) (ne : p.scope ≠ q.scope) :
    MixMenu.prob (U.proposals K)
      (fun z => (∀ i ∈ p.scope ∪ q.scope, Index.active z i) ∧ p.Holds z.read ∧ q.Holds z.read) ≤
      36*c^4/(d.H : ℝ)^2 := by
  let s := p.scope ∪ q.scope
  by_cases ok : Index.Compatible s
  · apply le_trans _ (U.pair_uniform K (Index.chosen s) (Index.chosen_good s) b.pos b.tuple
      b.pending b.noise p q (Index.chosen_dom s ok) ne)
    apply Pick.Law.avg_mono
    intro z _
    by_cases hz : ∀ i ∈ s, Index.active z i
    · have ez : ∀ i ∈ p.scope ∪ q.scope, Index.active z i := hz
      simp only [MixMenu.hit_and,MixMenu.hit_true ez,
        MixMenu.hit_true (Index.chosen_active s hz)]
      exact le_rfl
    rw [MixMenu.hit_false (fun g => hz g.1)]
    unfold MixMenu.hit
    split <;> norm_num
  apply Pick.Law.avg_le
  intro z _
  rw [MixMenu.hit_false (fun h => ok (Index.compatible s (z := z) h.1))]
  positivity

#print axioms specified
#print axioms two_numbers
end Windows

end Cut.MixWeight
