import Cut.MixMenuDegreePair

/-!
Physical resources may be indexed by integers. Only those that
occur in at least one request need menus.
-/

namespace Cut.MixMenu.Scheme
open Finset
open scoped Classical
noncomputable section

variable {X R : Type*} [Fintype X] {b d : ℕ} (s : Scheme X R b d)

def active := univ.biUnion s.ask

theorem active_bound : s.active.card ≤ Fintype.card X*b := by
  simpa only [card_univ] using (card_biUnion_le_card_mul univ s.ask b (fun x _ => s.width x))

def narrower (x : X) := (univ : Finset ↥s.active).filter fun r => r.val ∈ s.ask x

theorem narrowing (x : X) : (s.narrower x).card ≤ b := by
  apply le_trans _ (s.width x)
  exact card_le_card_of_injOn Subtype.val
    (fun _ m => (mem_filter.mp m).2) (fun _ _ _ _ e => Subtype.ext e)

def finite : Scheme X ↥s.active b d where
  ask := s.narrower
  target := s.target
  pos := s.pos
  width := s.narrowing
  degree i := by
    refine le_trans (card_le_card ?_) (s.degree i.val)
    intro a ha
    simpa [narrower] using ha
  lo := s.lo
  hi := s.hi

theorem same {x y : X} :
    Disjoint (s.finite.ask x) (s.finite.ask y) ↔ Disjoint (s.ask x) (s.ask y) := by
  constructor
  · intro h
    apply disjoint_left.mpr
    intro i hi hj
    have mem : i ∈ s.active := mem_biUnion.mpr ⟨x,mem_univ _,hi⟩
    have mi : (⟨i,mem⟩ : ↥s.active) ∈ s.finite.ask x := mem_filter.mpr ⟨mem_univ _,hi⟩
    exact disjoint_left.mp h mi (mem_filter.mpr ⟨mem_univ _,hj⟩)
  intro h
  exact disjoint_left.mpr fun _ hi hj =>
    disjoint_left.mp h (mem_filter.mp hi).2 (mem_filter.mp hj).2

abbrev Coord := X ⊕ ↥s.active

theorem total : Fintype.card s.Coord ≤ Fintype.card X*(1+b) := by
  change Fintype.card (X ⊕ ↥s.active) ≤ _
  rw [Fintype.card_sum,Fintype.card_coe,mul_add,mul_one]
  exact Nat.add_le_add_left s.active_bound _

#print axioms same
#print axioms total

end
end Cut.MixMenu.Scheme
