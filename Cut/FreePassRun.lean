import Cut.FreePassActs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fin.Basic

/-!
Extending an arbitrary group of paths by free passes. Only the number
of new edges per path matters for the length calculation. The reserved
permutation at the end restores the prescribed destinations.
-/

namespace Cut.Exchange

open List

abbrev Choices (S : Finset (ℕ → ℕ)) (t : ℕ) := Fin t → Bool → S

/-- The two edges at Y position n of a free pass start on consecutive
X blocks. The free passes begin after d passes. -/
def freeEdge (p d i : ℕ) (b : Bool) (f : ℕ → ℕ) (n : ℕ) : ℕ × ℕ :=
  (d*p+i*p+b.toNat*p+f n, d*p+i*p+n)

def Realizes {S : Finset (ℕ → ℕ)} {t : ℕ} (p d : ℕ)
    (c : Choices S t) (ps : List Path) : Prop :=
  ∀ (i : Fin t) b n, n < p → freeEdge p d i.val b (c i b).val n ∈ ps.flatMap Path.edges

variable {p r d t Q : ℕ} {S : Finset (ℕ → ℕ)} {ps : List Path} {σ len : ℕ → ℕ}

theorem Acts.grow_free (h : Acts p r d ps σ len) (ok : ∀ f ∈ S, Admissible p r f)
    (c : Choices S t) :
    ∃ qs γ, Acts p r (d+t) qs γ (fun z => len z + 2*t) ∧ Realizes p d c qs := by
  induction t with
  | zero =>
    exact ⟨_,_,h.congr (fun _ _ => ⟨rfl, by omega⟩),fun i => Fin.elim0 i⟩
  | succ t ih =>
    obtain ⟨qs,γ,hq,real⟩ := ih (fun i => c i.castSucc)
    obtain ⟨ws,τ,hw,seen⟩ := two_matchings (ok _ (c (Fin.last t) false).property)
      (ok _ (c (Fin.last t) true).property)
    obtain ⟨us,hu,old,new⟩ := hq.compose_edges hw
    refine ⟨us,_,hu.congr (τ := τ ∘ γ) (fun _ _ => ⟨rfl,by omega⟩),?_⟩
    intro i b n hn
    cases i using Fin.lastCases with
    | cast j => exact old _ (real j b n hn)
    | last =>
      cases b
      · simpa only [freeEdge,Fin.val_last,Bool.toNat_false,Nat.zero_mul,Nat.add_zero,
          Nat.add_mul] using new _ (seen n hn).1
      · simpa only [freeEdge,Fin.val_last,Bool.toNat_true,Nat.one_mul,Nat.add_mul,
          Nat.add_assoc] using new _ (seen n hn).2

/-- A fixed number of passes suffices for any permutation at the
chosen width. -/
def PermuteAt (p r Q : ℕ) : Prop :=
  ∀ γ : ℕ → ℕ, ((range p).map γ).Perm (range p) →
    ∃ qs, Acts p r Q qs γ (fun _ => 2 * Q)

theorem Acts.extend_free (h : Acts p r d ps σ len) (ok : ∀ f ∈ S, Admissible p r f)
    (c : Choices S t) (permute : PermuteAt p r Q) :
    ∃ qs, Acts p r (d+t+Q) qs σ (fun z => len z + 2*(t+Q)) ∧ Realizes p d c qs := by
  obtain ⟨ws,γ,hw,seen⟩ := h.grow_free ok c
  obtain ⟨τ,hτ,fixup⟩ := between_marks hw.perm h.perm
  obtain ⟨us,hu⟩ := permute τ hτ
  obtain ⟨qs,hq,old,_⟩ := hw.compose_edges hu
  exact ⟨qs,hq.congr (fun i hi => ⟨fixup i hi,by omega⟩),
    fun i b n hn => old _ (seen i b n hn)⟩

#print axioms Acts.extend_free

end Cut.Exchange
