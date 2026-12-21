import Cut.MixPlaceTrace
import Cut.MixWeightNumerical

/-!
The only exceptional pair is a vertex and its own ungrouped
contact. All other pairs charge two distinct index tests.
-/

namespace Cut.MixPlace
open MixWeight MixSelect MixRepair Finset
open MixMenu (prob)
open scoped Classical
noncomputable section

variable {V J C W S : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
    [Fintype S] {M B : ℕ} {P : Plan V J C W path}
namespace Setting
variable (s : Setting P S M B)
    [DecidableEq W] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

def Exceptions (T : ℤ → Finset V) :=
  ∀ i, ∀ z ∈ P.rows i, s.keep i z → ∀ x a, Edge.contact x a ∈ P.arcs i →
    billed P s.zero z (.contact x a) →
    Asset.length (z.label x-a) ∈ (order P s.site M B s.zero i z).left → x ∈ T a

def present (o : s.Obj) (i : C) (z : Result V W) :=
  o ∈ (order P s.site M B s.zero i z).pack path

variable {i : C} {z : Result V W} {o q : s.Obj} {T : ℤ → Finset V}

theorem distinct (m : z ∈ P.rows i) (keep : s.keep i z) (exc : s.Exceptions T)
    (ho : s.present o i z) (hq : s.present q i z) (ne : q ≠ o)
    {a b : V ⊕ Edge V} (ha : s.Witness i z o a) (hb : s.Witness i z q b) :
    Plan.AllowedPair T a b := by
  refine ⟨?_,?_,?_⟩
  · intro eq
    subst b
    have d := (order P s.site M B s.zero i z).clean s.positive
      (valid P _ s.simple s.range m) ho hq ne.symm
    exact disjoint_left.mp d ha.2.2.1 hb.2.2.1
  · rintro x v _ rfl
    have g := hb.2.2.2 _ rfl
    exact exc i z m keep x v (P.mem_arcs.mpr (P.mem_right.mp hb.1)) g.1 g.2
  rintro x v _ rfl
  have g := ha.2.2.2 _ rfl
  exact exc i z m keep x v (P.mem_arcs.mpr (P.mem_right.mp ha.1)) g.1 g.2

theorem both {c : ℝ} (rate : Rate P.d P.D (Fintype.card W) c)
    {k n : ℕ} (size : P.Bounded k) (exc : s.Exceptions T) (small : ∀ a, (T a).card ≤ n)
    (ho : s.Numeric o) (hq : s.Numeric q) (ne : q ≠ o) :
    s.sheet.mass (fun e => s.present o e.1 e.2 ∧ s.present q e.1 e.2) ≤ P.pairCost c k n := by
  let F (i : C) (z : Result V W) := s.keep i z ∧ s.present o i z ∧ s.present q i z
  refine (s.upper F (fun _ _ _ a b => ⟨a,b⟩)).trans
    (P.numerical_pair rate size small F (s.value o) (s.value q) ?_)
  rintro i z m ⟨keep,a,b⟩
  obtain ⟨v,u⟩ := s.witness ho (valid P _ s.simple s.range m) a
  obtain ⟨t,w⟩ := s.witness hq (valid P _ s.simple s.range m) b
  exact ⟨v,u.1,t,w.1,s.distinct m keep exc a b ne u w,u.2.1,w.2.1⟩

#print axioms both

end Setting
end
end Cut.MixPlace
