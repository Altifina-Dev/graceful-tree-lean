import Cut.MixPlaceDemand

/-!
Only the original mark weights are subtracted. Since each ordinary
capacity is at least one half, common scaling absorbs the full
increase coming from the repair of raw component outcomes.
-/

namespace Cut.MixPlace
open MixWeight MixSelect MixRepair Finset
open MixMenu (prob)
open scoped Classical
noncomputable section

variable {V J C W S : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
    [Fintype S] {M B : ℕ} {P : Plan V J C W path}

theorem absorb {x y t : ℝ} (pos : 0 ≤ t) (small : t ≤ 1)
    (room : 1/2 ≤ y) (increase : x ≤ y + (1-t)/2) : t*x ≤ y := by
  refine (mul_le_mul_of_nonneg_left increase pos).trans ?_
  nlinarith [mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr room),
    sq_nonneg (1-t)]

namespace Setting
variable (s : Setting P S M B)
    [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

structure Affordable : Prop where
  vertices : Fintype.card V/(P.d.H:ℝ) + Fintype.card V * P.increase ≤ 1 + (1-s.scale)/2
  edges : P.d.upper P.ω + P.s.card*(4*P.increase) ≤ 1 + (1-s.scale)/2

variable {r : ℕ} {K : ℤ} (p : MixMark.Library path M K r)
    (c : MixMenu.Rates (MixMark.width r)) (z : Tuple path → ℝ)

theorem fits (a : s.Affordable) (eq : P.D = p.measure c z)
    (thin : (c.θ+c.ψ)*(MixMark.width r:ℝ) ≤ 1/6)
    (b : Asset) (ok : b ∈ numbers path M) :
    s.demand b ≤ LibraryAccess.supply (p.measure c z) s.zero b := by
  have cap (v : Asset) := (p.freq_cap c v).trans thin
  have aux (q : Bool) (v : Asset) : (if q then p.freq c v else 0) ≤ 1/6 := by
    split
    · exact cap v
    norm_num
  obtain ⟨j,_,_,e|e|e⟩ := mem_numbers.mp ok
  · rw [e,LibraryAccess.supply]
    refine (s.labels j).trans (absorb s.pos s.small ?_ ?_)
    · rw [p.label_freq]
      linarith only [cap (.label j),cap (MixMark.head path M j),
        aux path (MixMark.head path M (j-gap M))]
    rw [eq]
    linarith only [a.vertices]
  · rw [e,LibraryAccess.supply]
    refine (s.lengths j).trans (absorb s.pos s.small ?_ ?_)
    · rw [p.fee_freq,p.anchor_freq]
      linarith only [cap (.length j),aux s.zero (MixMark.head path M j)]
    rw [eq]
    linarith only [a.edges]
  rw [e,MixMark.head,LibraryAccess.supply,← eq]
  exact s.pending j

#print axioms fits

end Setting
end
end Cut.MixPlace
