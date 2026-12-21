import Cut.MixMarkTrack

/-!
Gather the reserve and closing tests. The two middle lists are
kept separate. The larger neighbor bound can be chosen after
the required accuracy for the ordinary components.
-/

namespace Cut.MixMark.Library
open MixRepair MixMenu Finset MixClose
open scoped Classical
noncomputable section

def stiffness (r d Δ : ℕ) :=
  let n := influence (MixMark.width r)
  max (max (max (max (max (Sensitivity r) n) (n*1)) (n*4)) (n*middleLoad d)) (n*middleLoad Δ)

def quota (M d Δ : ℕ) := 100*M^2 + (200*M)^24 + 1 + (M+3) + 2*M + (2*M)^3 +
  (5*M)^(d+1) + (5*M)^(Δ+1)

variable {path : Bool} {M S d Δ L r : ℕ} {K : ℤ} (p : Library path M K r)
    (c : Rates (MixMark.width r))

def watch {V : Type*} (A : ℕ → Finset V) (z : ℕ → V → ℤ) (S d Δ : ℕ) :=
  p.audit c ∪ p.readCounts c p.monitors ∪
    p.request c (offerCases S) A (offerAsk z) ∪
    p.request c (longCases path M) (longList path M) (longAsk path M) ∪
    p.request c (middleCases M d) (middleList M) middleAsk ∪
    p.request c (middleCases M Δ) (middleList M) middleAsk

theorem watch_size {V : Type*} (A : ℕ → Finset V) (z : ℕ → V → ℤ)
    (short : 10*S ≤ M) :
    (p.watch c A z S d Δ).card ≤ quota M d Δ := by
  have k := p.scale.size
  have m := p.scale.small
  have big : 1 ≤ M := by omega
  have a : (p.audit c).card ≤ 100*M^2 + (200*M)^24 + 1 := by
    have le : K.toNat ≤ M := by omega
    refine (p.audit_size c).trans ?_
    rw [Int.toNat_natCast]
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ le) _) _) _
  have b := p.monitors_size c
  rw [Int.toNat_natCast] at b
  unfold watch quota
  refine (card_union_le _ _).trans (Nat.add_le_add ?_
    (card_image_le.trans (middleCases_size big Δ)))
  refine (card_union_le _ _).trans (Nat.add_le_add ?_
    (card_image_le.trans (middleCases_size big d)))
  refine (card_union_le _ _).trans (Nat.add_le_add ?_
    (card_image_le.trans (longCases_size path big)))
  refine (card_union_le _ _).trans (Nat.add_le_add ?_
    (card_image_le.trans (offerCases_size S M short big)))
  exact (card_union_le _ _).trans (Nat.add_le_add a b)

variable {T : MixSupply.Tree} {B : Board T} {A : ℕ → Finset T.V} {z : ℕ → T.V → ℤ}

theorem watch_stable (a : MixOpen.Menu T B.P B.p M S L A z) (zero : 0 ∈ B.labels) :
    Uniform (stiffness r d Δ) (p.watch c A z S d Δ) := by
  have big : 1 ≤ M := by have := p.scale.size; have := p.scale.small; omega
  have base : Uniform (Sensitivity r) (p.audit c) := p.stable_audit c
  unfold watch stiffness
  refine Uniform.union (Uniform.union (Uniform.union (Uniform.union
    (base.union (p.counts_stable c _)) ?_) ?_) ?_) ?_
  · exact p.request_stable c (fun _ m => (offer_valid path a zero m).1)
  · exact p.request_stable c (fun _ m => (long_valid m).1)
  · exact p.request_stable c (fun _ m => (middle_valid path big m).1)
  exact p.request_stable c (fun _ m => (middle_valid path big m).1)

#print axioms watch_size
#print axioms watch_stable

end
end Cut.MixMark.Library
