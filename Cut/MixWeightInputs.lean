import Cut.MixWeightStandard

/-! Sufficient inputs for a choice of grouped rows. The last
threshold only requires a constant plus the largest surviving
unlisted contact count to fit a prescribed fraction of H. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

namespace Plan
open Windows

variable {V J C W : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
variable (P : Plan V J C W path)

theorem windows_size (i : C) : (P.windows i).card ≤ (P.block i).card := by
  apply card_le_card_of_injOn P.first
  · intro w hw
    exact P.mem_block.mpr (P.mem_windows.mp hw)
  intro x _ y _ e
  exact (P.U.inj e).1

theorem row_size {k : ℕ} (size : P.Bounded k) (i : C) :
    (P.block i).card + (P.arcs i).card + (P.windows i).card + 1 ≤ 3*k+1 := by
  obtain ⟨_,_⟩ := size i
  have := P.windows_size i
  omega

variable {P} {u k n : ℕ} {ε α ξ c η : ℝ} {S : Type*} [Fintype S]

def lightThreshold (c : ℝ) (k n : ℕ) :=
  22*k + 8*k*pairFactor c + 22*n

structure SelectionInputs (P : Plan V J C W path)
    (site : S → ℤ) (ε α ξ c η : ℝ) (k n : ℕ) : Prop where
  width : ∀ i, (P.block i).card + (P.arcs i).card + (P.windows i).card + 1 ≤ 3*k+1
  size : P.Bounded k
  scale : 0 ≤ retain ε
  small : retain ε ≤ 1
  vertices : Fintype.card V/(P.d.H:ℝ) + Fintype.card V * P.increase ≤ 1 + (1-retain ε)/2
  edges : P.d.upper P.ω + P.s.card*(4*P.increase) ≤ 1 + (1-retain ε)/2
  rate : Rate P.d P.D (Fintype.card W) c
  cheap : 2*k*P.singleCost ≤ η
  joint : P.pairCost c k n ≤ η
  low : ξ ≤ 1/6
  room : (∑ i, ((univ.filter (fun x => Edge.contact x (site i) ∈ P.s)).card : ℝ))*(1+α/2)
      ≤ P.d.H
  pos : 0 ≤ 1+α/2
  slack : 1+α/4 ≤ (1-6*ξ)*(1+α/2)
  lab : ∀ x, 1 + 8*P.d.p.labelRate (P.L.role x) + P.increase*P.d.H ≤ 1+α/4

theorem Accurate.inputs (h : P.Accurate ε u k c) (many : P.d.p.Plenty α)
    (room : 10000*ε ≤ α) (thin : 0 ≤ ξ) (cost : 48*ξ ≤ α)
    (site : S → ℤ) (inj : Function.Injective site)
    (A : Finset V) (free : ∀ x ∈ A, ∀ a, Edge.contact x a ∉ P.s)
    (large : 2*α*P.d.H ≤ (A.card : ℝ))
    (light : lightThreshold c k n ≤ η*P.d.H) :
    SelectionInputs P site ε α ξ c η k n := by
  have q := h.toPrecision
  refine ⟨P.row_size h.size,h.size,retain_nonneg h.tiny,retain_le h.pos.le,
    q.affordable.1,q.affordable.2,h.rate,q.component_cost k ?_,q.pair_cost c k n ?_,
    by linarith only [cost,many.small],q.share site many room inj A free large,
    by linarith only [many.pos],Precision.slack many thin cost,q.grouped many room⟩
  · have a : 0 ≤ 8*k*pairFactor c := by unfold pairFactor; positivity
    unfold lightThreshold at light
    linarith only [a,light,Nat.cast_nonneg (α := ℝ) n]
  unfold lightThreshold at light
  linarith only [light,Nat.cast_nonneg (α := ℝ) k]

#print axioms Accurate.inputs
end Plan

end Cut.MixWeight
