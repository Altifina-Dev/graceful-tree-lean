import Cut.Dict
import Mathlib.Data.Fintype.BigOperators

/-!
The resource menus for ordinary rows. Each offer is identified by its
designation and seed. Selection of that offer at every position of the
row activates it. Any small compatible family can be activated by
fixing at most the sum of its row sizes in the product of menus.
-/

namespace Cut.Dict
open Finset

variable {A S R : Type*} [DecidableEq A] [DecidableEq S] [DecidableEq R]
    {P : Data A S R} {L b B K : ℕ} {D : A → Finset S}

/-- All ordinary proposals incident with x. -/
def offers (P : Data A S R) (D : A → Finset S) (x : R) : Finset (A × S) :=
  P.tags.biUnion fun a =>
    ((D a).filter (fun t => x ∈ P.row a t)).image (fun t => (a,t))

theorem mem_offers {a : A} {t : S} {x : R} :
    (a,t) ∈ offers P D x ↔ a ∈ P.tags ∧ t ∈ D a ∧ x ∈ P.row a t := by
  simp [offers]

theorem Library.menu_bound (h : Library P L b B D)
    (targets : ∀ x, load P.tags P.target x ≤ K) (x : R) :
    (offers P D x).card ≤ B+K*L := by
  exact (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))).trans
    (h.incidence targets x)

/-- A partial choice of menu options on U. In particular, if every
menu has at most W equiprobable options and U has at most n positions,
the specified outcome has probability at least W to the power −n. -/
def Forces (P : Data A S R) (D : A → Finset S) (Q : Finset A) (f : Q → S)
    (U : Finset R) (g : ∀ x ∈ U, A × S) :=
  g ∈ U.pi (offers P D) ∧ ∀ a : Q, ∀ x ∈ P.row a (f a),
    ∃ hx : x ∈ U, g x hx = (a.1,f a)

theorem force {Q : Finset A} {f : Q → S}
    (sub : Q ⊆ P.tags) (inD : ∀ a : Q, f a ∈ D a)
    (joint : ∀ a j : Q, a ≠ j → Disjoint (P.row a (f a)) (P.row j (f j)))
    (width : ∀ a : Q, (P.row a (f a)).card ≤ b) :
    ∃ (U : Finset R) (g : ∀ x ∈ U, A × S), U.card ≤ Q.card*b ∧ Forces P D Q f U g := by
  let U := Q.attach.biUnion (fun a => P.row a (f a))
  have small : U.card ≤ Q.card*b := by
    have := card_biUnion_le_card_mul Q.attach (fun a => P.row a (f a)) b (fun a _ => width a)
    rwa [card_attach] at this
  have pick (x : R) (hx : x ∈ U) : ∃ a : Q, x ∈ P.row a (f a) := by
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
    exact ⟨a,ha⟩
  choose i hi using pick
  let g : ∀ x ∈ U, A × S := fun x hx => ((i x hx).1,f (i x hx))
  refine ⟨U,g,small,mem_pi.mpr ?_,?_⟩
  · intro x hx
    exact mem_offers.mpr ⟨sub (i x hx).property,inD _,hi _ _⟩
  · intro a x h
    have hx : x ∈ U := mem_biUnion.mpr ⟨a,mem_attach _ _,h⟩
    have eq : i x hx = a := by
      by_contra hn
      exact disjoint_left.mp (joint _ _ hn) (hi x hx) h
    exact ⟨hx,by simp [g,eq]⟩

omit [DecidableEq A] [DecidableEq S] in
theorem finite_choices {E : Type*} (U : Finset R) (menu : R → Finset E)
    {n W : ℕ} (size : U.card ≤ n) (pos : 0 < W) (bound : ∀ x, (menu x).card ≤ W) :
    (U.pi menu).card ≤ W^n := by
  rw [card_pi]
  calc
    _ ≤ ∏ _x ∈ U, W := prod_le_prod' (fun x _ => bound x)
    _ = W^U.card := prod_const W
    _ ≤ _ := Nat.pow_le_pow_right pos size

/-- At most forty-two options must be fixed in order to activate
all six designations. Additional menu options can be included by
using the corresponding larger bound in finite_choices. -/
theorem Library.six_offers (h : Library P L b B D)
    (targets : ∀ x, load P.tags P.target x ≤ K)
    {Q : Finset A} (sub : Q ⊆ P.tags) (small : Q.card ≤ 6) (ok : Compatible Q P.target)
    (width : b ≤ 7) (many : 50 ≤ L) :
    ∃ (f : Q → S) (U : Finset R) (g : ∀ x ∈ U, A × S),
      (∀ a : Q, f a ∈ D a) ∧ U.card ≤ 42 ∧ Forces P D Q f U g ∧
      (U.pi (offers P D)).card ≤ (B+K*L+1)^42 := by
  obtain ⟨f,inD,joint⟩ := h.six sub small ok width many
  obtain ⟨U,g,sz,forces⟩ := force sub inD joint
    (fun a => h.width _ (sub a.property) _ (inD a))
  have limit : U.card ≤ 42 := sz.trans (Nat.mul_le_mul small width)
  exact ⟨f,U,g,inD,limit,forces,finite_choices _ _ limit (by omega)
    (fun x => (h.menu_bound targets x).trans (Nat.le_succ _))⟩

#print axioms Library.six_offers

end Cut.Dict
