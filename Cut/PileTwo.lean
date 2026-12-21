import Cut.PilePrune
import Cut.PileOne

/-!
Two large piles. The only task on the small tree is to return
a pair of identical lists, supported around zero and P.
-/

namespace Cut.Piles

open G57 SimpleGraph Finset
open scoped Classical
universe u

def ReturnCore : Prop :=
  ∀ {V : Type u} [Fintype V] (R : Rooting V) (a : V → Prop) {x y : V} {D P : ℕ},
    x ≠ y → Double.Eligible R a x y → Root.Λ * Fintype.card V ≤ D → 4*D < P →
    Double.Bare R a x y ∨ Double.Restored R a x y D P ∨ Double.Restored R a y x D P

variable {V : Type u} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {R : Rooting V} {K : Finset V} {x y : V}

private theorem set_positions {q : ℕ} (h : 1 ≤ q)
    (s : 100*Root.Λ*q ≤ (pile T x).card) :
    1 ≤ 3*Root.Λ*q ∧ ∃ P, Even P ∧ P + 3*Root.Λ*q ≤ Fintype.card V-1 ∧
      Fintype.card V-1 ≤ P + 3*Root.Λ*q+1 ∧ 4*(3*Root.Λ*q) < P ∧
      Fintype.card V = Fintype.card V-1+1 := by
  let D := 3*Root.Λ*q
  have huge := s.trans (card_le_univ _)
  have lh : 1 ≤ Root.Λ := by decide
  have pos : 1 ≤ Root.Λ*q := (Nat.mul_le_mul lh h)
  rw [Nat.mul_assoc] at huge
  have e : D = 3*(Root.Λ*q) := Nat.mul_assoc _ _ _
  let k := (Fintype.card V-1-D)/2
  change 1 ≤ D ∧ _
  refine ⟨by omega,2*k,⟨k,by omega⟩,?_⟩
  change 2*k + D ≤ _ ∧ _ ≤ 2*k + D+1 ∧ 4*D < 2*k ∧ _
  unfold k
  omega

theorem two_of_core (core : ReturnCore.{u}) (ht : T.IsTree) (ne : x ≠ y)
    (q : 1 ≤ Fintype.card V - leaves T)
    (s : 100*Root.Λ*(Fintype.card V - leaves T) ≤ (pile T x).card)
    (t : 100*Root.Λ*(Fintype.card V - leaves T) ≤ (pile T y).card) : Graceful T := by
  let D := 3*Root.Λ*(Fintype.card V - leaves T)
  obtain ⟨d,P,ev,lo,hi,wide,size⟩ := set_positions q s
  change 1 ≤ D at d
  have res : 21*D ≤ 100*Root.Λ*(Fintype.card V - leaves T) := by
    unfold D
    rw [Nat.mul_assoc 3,Nat.mul_assoc 100]
    omega
  have nx := root_not_leaf ((show 2 ≤ 21*D by omega).trans (res.trans s))
  have ny := root_not_leaf ((show 2 ≤ 21*D by omega).trans (res.trans t))
  obtain ⟨R,hr,hg⟩ := Rooting.exists_graph ht x
  have based : Based T R := ⟨hg,by rw [hr]; exact nx⟩
  obtain ⟨K,b⟩ := trim based x y
  let u : K := ⟨x,b.retain _ nx⟩
  let v : K := ⟨y,b.retain _ ny⟩
  have diff : u ≠ v := fun e => ne (congrArg Subtype.val e)
  have short : Root.Λ*Fintype.card K ≤ D := by
    unfold D
    apply (Nat.mul_le_mul_left _ b.size).trans
    rw [← Nat.mul_assoc,Nat.mul_comm Root.Λ 3]
  have left : 21*D ≤ demand T K u := (res.trans s).trans_eq b.first.symm
  have right : 21*D ≤ demand T K v := (res.trans t).trans_eq b.last.symm
  have even (z : K) (zu : z ≠ u) (zv : z ≠ v) : Even (demand T K z) :=
    b.even z (fun h => zu (Subtype.ext h)) (fun h => zv (Subtype.ext h))
  have elig : Double.Eligible b.core b.active u v := Trim.eligible (u := u) (v := v) b nx ny
  rcases core b.core b.active diff elig short wide with bare|ok|ok
  · exact Trim.finish_bare (u := u) (v := v) b diff hr bare
  · exact b.toPrune.label d ev lo hi wide size left right even ok
  · exact b.toPrune.label d ev lo hi wide size right left (fun z zv zu => even z zu zv) ok

#print axioms two_of_core

end Cut.Piles
