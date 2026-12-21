import Cut.MixWeightLoss
import Cut.MixWeightPair

/-! Actual proposal loads for all vertices and edges, counting
the pending zero-site contact on the length side. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Windows
variable {V J C W : Type*} {L : Layout V J C} {path : Bool} (U : Windows L path W)
variable {d : Draw} {D : Reserve path}
variable [Fintype W] [DecidableEq W] (K : Correction d D (Fintype.card W))
variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def labelLoad (j : ℤ) :=
  (U.proposals K).avg (fun z => ∑ x, U.ordinaryVertex (hit j) x z)

def lengthLoad (s : Finset (Edge V)) (j : ℤ) :=
  (U.proposals K).avg (fun z => ∑ g ∈ s, U.ordinaryEdge d.H (hit j) g z)

def labelLoss (D : Reserve path) (j : ℤ) :=
  ∑ i : Pos path, D.rows (fun u => hit j (tuple path u i))

variable {ω : ℝ} {s : Finset (Edge V)} {o : ℕ}

theorem marking (a : ℤ) :
    (U.proposals K).avg (fun z => ∑ w, Outcome.pending (hit a) (z.windows w)) = D.mark a :=
  U.pending_total K (hit a)

theorem labels_le (m : L.Regular d ω s o) (j : ℤ) :
    U.labelLoad K j ≤ Fintype.card V/(d.H : ℝ) - labelLoss D j := by
  rw [labelLoad,U.label_change K (hit j),Pick.Law.avg_sum]
  exact sub_le_sub (L.place_labels d m j) le_rfl

theorem length_eq (h : U.Fits s) (a : ∀ g ∈ s, L.Admissible g) (j : ℤ) :
    U.lengthLoad K s j = L.demand d s j - stepLoss D (hit j) := by
  rw [lengthLoad,U.edge_change s K h a (hit j),Pick.Law.avg_sum]
  rfl

theorem lengths_le (w : 0 ≤ ω) (m : L.Regular d ω s o) (h : U.Fits s) (j : ℤ) :
    U.lengthLoad K s j ≤ d.upper ω - stepLoss D (hit j) := by
  rw [U.length_eq K h m.valid]
  exact sub_le_sub ((L.point d w m).2.1 j) le_rfl

theorem lengths_high (m : L.Regular d ω s o) (h : U.Fits s) {j : ℤ}
    (hi : 4*(d.H-1) < 5*j) : U.lengthLoad K s j = L.demand d s j := by
  rw [U.length_eq K h m.valid,Reserve.step_zero K.valid hi,sub_zero]

theorem prefix_load (w : 0 ≤ ω) (m : L.Regular d ω s o) (h : U.Fits s)
    {r : ℤ} (pos : 0 ≤ r) (room : r+d.R < d.H) (hi : 4*(d.H-1) < 5*(d.H-r)) :
    (r : ℝ)*(d.p.beta d.H - d.err ω) - d.R*d.p.beta d.H ≤ top d.H r (U.lengthLoad K s) ∧
      top d.H r (U.lengthLoad K s) ≤ (r : ℝ)*d.upper ω := by
  have eq : top d.H r (U.lengthLoad K s) = top d.H r (L.demand d s) := by
    apply sum_congr rfl
    intro i b
    rw [mem_ranks] at b
    exact U.lengths_high K m h (by omega)
  rw [eq]
  exact L.prefix_bounds d w m pos room

#print axioms marking
#print axioms labels_le
#print axioms lengths_le
#print axioms prefix_load
end Windows

end Cut.MixWeight
