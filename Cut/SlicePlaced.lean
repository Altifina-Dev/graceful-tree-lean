import Cut.SliceForced
import Cut.HeavyCollect

/-!
Maintain the original path and the positions already prescribed.
Before the supplier stage the only prescribed sites beyond the
path are groups of eight. At all stages the other color class
uses a single narrow window plus the original high endpoint.
-/

namespace Cut.Slice

open G57 Finset ScaleHigh Piles
open scoped Classical

variable {V : Type*}

def main (R : Rooting V) (χ : V → Bool) (x : V) := χ x == χ R.root

def group (S : ℤ) (z : Slot) :=
  ∃ d : ℤ, Parameter S d ∧ ∃ i : Heavy.Index, z = Heavy.slot S d i

def fixed (S : ℤ) (z : Slot) :=
  Offered S z ∨ ∃ i, |i| ≤ mu S ∧ z = reference S z.high i

def accepts (S : ℤ) (final : Bool) (z : Slot) :=
  group S z ∨ (final = true ∧ fixed S z)

structure Placed (S : ℤ) (R : Rooting V) (w x : V) (A : Finset V) (χ : V → Bool)
    (final : Bool) (H : Finset V) (f : V → Slot) : Prop extends Clean R H f where
  start : R.root ∈ H ∧ f R.root = zero
  top : w ∈ H ∧ f w = ⟨true,0⟩
  endpt : x ∈ H ∧ f x = ⟨false,2⟩
  zone : ∀ v ∈ H, v ≠ R.root → v ≠ w → v ≠ x →
    Extra S (main R χ v) (f v) ∨ (v ∈ side A χ (χ R.root) ∧ accepts S final (f v))

variable {S : ℤ} {R : Rooting V} {w x : V} {A H F : Finset V} {χ : V → Bool}
    {final : Bool} {f g : V → Slot} {k b : ℕ}

namespace Placed
variable (p : Placed S R w x A χ final H f)
include p

theorem keep (sub : H ⊆ F) (eq : Set.EqOn g f (H : Set V)) (clean : Clean R F g)
    (legal : ∀ v ∈ F, v ∉ H → Extra S (main R χ v) (g v) ∨
      (v ∈ side A χ (χ R.root) ∧ accepts S final (g v))) :
    Placed S R w x A χ final F g := by
  refine ⟨clean,⟨sub p.start.1,(eq p.start.1).trans p.start.2⟩,
    ⟨sub p.top.1,(eq p.top.1).trans p.top.2⟩,
    ⟨sub p.endpt.1,(eq p.endpt.1).trans p.endpt.2⟩,?_⟩
  intro v hv u a d
  by_cases y : v ∈ H
  · rw [eq y]
    exact p.zone _ y u a d
  exact legal _ hv y

theorem close (steps : Steps R b H F) (a : Large S) (bound : b ≤ 8)
    (few : (F.card : ℤ) ≤ 10000000*mu S) :
    ∃ h, Set.EqOn h f (H : Set V) ∧ Placed S R w x A χ final F h := by
  obtain ⟨h,old,q,spec⟩ := steps.place a (main R χ) bound few p.toClean
  exact ⟨h,old,p.keep steps.sub old q (fun v hv no => .inl (spec v hv no))⟩

theorem other (hx : χ x = χ R.root) {v : V} (hv : v ∈ H)
    (ne : χ v ≠ χ R.root) : Heavy.Near S (f v) ∧ (f v).depth%24 = 0 := by
  by_cases e : v = w
  · rw [e,p.top.2]
    exact ⟨⟨rfl,.inl rfl⟩,rfl⟩
  have n : v ≠ x := fun h => ne ((congrArg χ h).trans hx)
  have ex := (p.zone _ hv (fun h => ne (congrArg χ h)) e n).resolve_right
    (fun q => ne (side_mem.mp q.1).2)
  rw [show main R χ v = false by simp [main,ne]] at ex
  exact ⟨⟨ex.1,.inr ex.2.2⟩,ex.2.1⟩

theorem final_stage : Placed S R w x A χ true H f := by
  refine ⟨p.toClean,p.start,p.top,p.endpt,?_⟩
  intro v hv u a d
  rcases p.zone _ hv u a d with e|⟨y,h|⟨_,h⟩⟩
  · exact .inl e
  · exact .inr ⟨y,.inl h⟩
  exact .inr ⟨y,.inr ⟨rfl,h⟩⟩

end Placed
end Cut.Slice
