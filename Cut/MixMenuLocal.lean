import Cut.MixMenuDegreePair
import Cut.MixMenuSpare

/-!
For each affected entry, look at its original test and at all
authorizations involving it. A fixed bound on the number of
requests in a block suffices in both directions.
-/

namespace Cut.MixMenu
open Finset
open scoped Classical
noncomputable section

variable {I A G V B S : Type*} [Fintype I] [Fintype S] [DecidableEq I]

theorem Sites.bounded {d : ℕ} (p : Sites G B S) [Fintype G]
    (blocks : ∀ i, (univ.filter fun g => p.block g = i).card ≤ d) :
    Bounded (2+d) p.watch := by
  constructor
  · intro g
    exact (card_insert_le _ _).trans (by simp)
  rintro (g|i)
  · exact ⟨{g},by rw [card_singleton]; omega,fun x h => by simpa [watch,eq_comm] using h⟩
  exact ⟨_,(blocks i).trans (Nat.le_add_left _ _),
    fun x h => mem_filter.mpr ⟨mem_univ _,by simpa [watch,eq_comm] using h⟩⟩

namespace Bundle

variable (p : Bundle I A G V B S)

def primary (v : V) := (p.uses v).map (left I (G ⊕ B))

def verify (g : G) :=
  ((p.groups g).biUnion p.primary) ∪ (p.extra.watch g).map (right I (G ⊕ B))

theorem given_uses (g : G) : Uses (p.verify g) (p.given g) := by
  have dep (v) : Uses (p.primary v) (fun x : State I A G B S => p.accept v (first x)) :=
    (p.depends v).viewed _ Prod.fst
  exact (Uses.all (js := p.groups g) (fun v _ => dep v)).both
    ((p.extra.local_grant g).viewed _ Prod.snd)

variable [Fintype G]

def checks := Sum.elim (fun v => p.primary v ∪ (p.through v).biUnion p.verify) p.verify

theorem uses_checks (x : V ⊕ G) : Uses (p.checks x) (p.ready x) := by
  cases x with
  | inr g => exact p.given_uses g
  | inl v =>
    have alt := (Uses.some (js := p.through v) (fun g _ => p.given_uses g)).not
    have e : (fun x => ¬∃ g ∈ p.through v, p.given g x) =
        fun x => ¬∃ g, v ∈ p.groups g ∧ p.given g x := by simp [through]
    rw [e] at alt
    exact ((p.depends v).viewed (left I (G ⊕ B)) Prod.fst).both alt

def bound (n k d : ℕ) := n + k*(k*n+(2+d)) + (k*n+(2+d))

theorem bounded {n k d : ℕ} (u : Bounded n p.uses) (q : Bounded k p.groups)
    (blocks : ∀ i, (univ.filter fun g => p.extra.block g = i).card ≤ d) :
    Bounded (bound n k d) p.checks := by
  have pr : Bounded n p.primary := u.mapped _
  have gr : Bounded (k*n+(2+d)) p.verify :=
    (q.compose pr).both ((p.extra.bounded blocks).mapped _)
  exact (pr.both (q.rev.compose gr)).either gr

#print axioms bounded
#print axioms uses_checks

end Bundle
end
end Cut.MixMenu
