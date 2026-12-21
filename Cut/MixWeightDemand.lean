import Cut.MixWeightIndividual

/-! Regularity is a list of combinatorial conditions. Combining it
with the actual placement law now gives the pointwise estimates. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Draw

def upper (d : Draw) (ω : ℝ) :=
  d.p.beta d.H + (d.p.beta d.H + 4*d.p.deviation d.H)/span d.R + 5*d.p.beta d.H*ω

def err (d : Draw) (ω : ℝ) := 2*d.p.deviation d.H/span d.R + 5*d.p.beta d.H*ω

end Draw

namespace Layout
variable {V J C : Type*} (L : Layout V J C) (d : Draw)
variable [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def demand (s : Finset (Edge V)) (j : ℤ) := ∑ e ∈ s, L.edgeAt d e j

variable {ω : ℝ} {s : Finset (Edge V)} {o : ℕ}

theorem point (w : 0 ≤ ω) (a : L.Regular d ω s o) :
    (∀ e ∈ s, ∀ j, L.edgeAt d e j ≤ 10/(d.H : ℝ)) ∧
    (∀ j, L.demand d s j ≤ d.upper ω) ∧
    ∀ j, d.R < j → j+d.R < d.H → |L.demand d s j - d.p.beta d.H| ≤ d.err ω := by
  have sm (e : Edge V) (he : e ∈ s) (c : (L.law d.p e).isContact = true) :
      0 ≤ e.site ∧ (e.site : ℝ) ≤ ω*(d.R : ℝ) := by
    cases e with
    | mobile x y => simp [L.isContact] at c
    | contact x y => exact a.small _ he
  obtain ⟨_,one,up,mid⟩ :=
    d.val.point d.h d.r w (Regular.laws L a) Edge.site sm
  refine ⟨fun e he j => (L.upper_all d (a.valid _ he) j).trans (one _ he j).2,?_,?_⟩
  · intro j
    exact (sum_le_sum (fun e he => L.upper_all d (a.valid e he) j)).trans (up j)
  intro j hj hj'
  have eq := sum_congr (show s = s from rfl) fun e he =>
    L.place_edge d (a.valid e he) (d.r.trans_lt hj)
  unfold demand edgeAt atomAt
  rw [eq]
  exact mid j hj hj'

#print axioms point
end Layout

end Cut.MixWeight
