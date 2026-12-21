import Cut.Release
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-! Section 4. A packet is one copy of each permutation of the base
potentials, all multiplied by the number on one port. Regrouping transposes
the two column indices. -/

namespace Cut.Rotation
open Point List

abbrev Action := Point → Point

def both (es : List Edge) := es.flatMap fun e => [e,e.swap]

def images (ps : List Action) (e : Edge) : List Edge :=
  ps.map fun π => (π e.1, π e.2)

def Complete (es : List Edge) (ps : List Action) :=
  ∀ e ∈ es, (images ps e).Perm (both es)

def times (v : Pot) (z : ℤ) : Pot := fun i => z * v i

def packet (ps : List Action) (v : Pot) (z : ℤ) :=
  ps.map fun π => times (v ∘ π) z

def twoSigns (z : ℤ) := [z, -z]

theorem packet_column {ps : List Action} {es : List Edge} (hp : Complete es ps)
    (v : Pot) (z : ℤ) {e : Edge} (he : e ∈ es) :
    ((packet ps v z).map (read e)).Perm
      (es.flatMap fun d => twoSigns (z * read d v)) := by
  have H := (hp e he).map (fun d => z * read d v)
  simp only [images, both, map_map, Function.comp_def, map_flatMap, map_cons, map_nil] at H
  have h (d : Edge) : read d.swap v = -read d v := by
    simp [read,col]
  simp only [h, mul_neg] at H
  simpa only [packet, map_map, Function.comp_def, twoSigns, read, col, times, mul_sub] using H

def issue (es : List Edge) (ps : List Action) (u v : Pot) :=
  es.flatMap fun d => packet ps v (read d u)

theorem issue_column {ps : List Action} {es : List Edge} (hp : Complete es ps)
    (u v : Pot) {e : Edge} (he : e ∈ es) :
    ((issue es ps u v).map (read e)).Perm (es.flatMap fun d =>
      es.flatMap fun f => twoSigns (read d u * read f v)) := by
  rw [issue,map_flatMap]
  exact Perm.flatMap_left _ (fun d _ => packet_column hp v (read d u) he)

theorem transpose {α β γ : Type*} (xs : List α) (ys : List β) (f : α → β → List γ) :
    (xs.flatMap fun x => ys.flatMap (f x)).Perm
      (ys.flatMap fun y => xs.flatMap (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [flatMap_cons]
    exact (ih.append_left _).trans (flatMap_append_perm _ _ _)

theorem regroup {ps : List Action} {es : List Edge} (hp : Complete es ps)
    (u v : Pot) {e : Edge} (he : e ∈ es) :
    ((issue es ps u v).map (read e)).Perm ((issue es ps v u).map (read e)) := by
  refine (issue_column hp u v he).trans ?_
  refine Perm.trans ?_ (issue_column hp v u he).symm
  have H := transpose es es (fun d f => twoSigns (read d u * read f v))
  simpa only [mul_comm] using H

/-- Dropping the identity copy at multiplier one releases the desired row.
All columns are conserved as multisets. -/
theorem remove_identity {e₀ : Edge} {es : List Edge} {ps : List Action}
    (hp : Complete (e₀ :: es) (id :: ps)) (u v : Pot) (hone : read e₀ v = 1) :
    ∃ B : List Pot, ∀ e ∈ e₀ :: es, ((issue (e₀ :: es) (id :: ps) u v).map (read e)).Perm
      (read e u :: B.map (read e)) := by
  have H : times (u ∘ id) 1 = u := by funext a; simp [times]
  refine ⟨packet ps u 1 ++ issue es (id :: ps) v u, ?_⟩
  intro e he
  have h := regroup hp u v he
  have ha : issue (e₀ :: es) (id :: ps) v u =
      u :: (packet ps u 1 ++ issue es (id :: ps) v u) := by
    rw [issue,flatMap_cons,hone,packet,map_cons,H]
    rfl
  rw [ha,map_cons] at h
  exact h

end Cut.Rotation

#print axioms Cut.Rotation.remove_identity
