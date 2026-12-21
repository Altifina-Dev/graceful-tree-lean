import Cut.MixMarkAccess

/-!
The reserve weights in the correction agree exactly with the
probabilities in the tests. This also accounts for a leaf contact
at zero when it is paid by a pending anchor.
-/

namespace Cut.MixMark.Library
open MixRepair MixMenu Finset MixDiffuse
open scoped Classical
noncomputable section

variable {path : Bool} {M K : ℤ} {r : ℕ} (p : Library path M K r)
    (c : Rates (width r)) (z : MixWeight.Tuple path → ℝ)

def freq (a : Asset) := prob (Pick.menus (p.menu c)) (p.mark c a)
def fractionFree (zero : Bool) (a : Asset) := prob (Pick.menus (p.menu c)) (p.permit c zero a)
def measure := reserve p.pool.store (c.θ+c.ψ) z

theorem projection (a : Asset) : (p.measure c z).rows (rowHits path a) = p.freq c a :=
  p.expectation c z a

theorem gap_value (hp : path) (u : Row)
    (m : u ∈ (p.measure c z).ordinary ++ (p.measure c z).packet) :
    u.b-u.a = gap M := by
  have h : u ∈ allRows p.pool.store := by simpa [measure,reserve] using m
  obtain ⟨i,_,e⟩ := List.mem_flatMap.mp h
  simpa using (p.fit i u e).gap hp

theorem anchor_freq (a : ℤ) :
    (p.measure c z).mark a = p.freq c (head path M a) :=
  (head_projection (p.gap_value c z) a).trans (p.projection c z _)

theorem fee_freq (j : ℤ) :
    MixWeight.Windows.stepLoss (p.measure c z) (MixWeight.hit j) = p.freq c (.length j) :=
  (fee_projection _).trans (p.projection c z _)

theorem label_freq (j : ℤ) :
    MixWeight.Windows.labelLoss (p.measure c z) j =
      p.freq c (.label j) + p.freq c (head path M j) +
      (if path then p.freq c (head path M (j-gap M)) else 0) := by
  rw [label_projection (p.gap_value c z) j,p.projection,p.anchor_freq,p.anchor_freq]

theorem freq_cap (a : Asset) : p.freq c a ≤ (c.θ+c.ψ)*(width r:ℝ) := by
  have h := p.pool.store.scarce c a
  exact h

theorem accepted (a b : ℤ) (zero : Bool) :
    p.fractionFree c zero (.anchor a b) = p.freq c (.anchor a b) := by
  apply prob_ext
  exact fun x _ => p.pool.store.mem_marked c x

#print axioms label_freq
#print axioms fee_freq

end
end Cut.MixMark.Library
