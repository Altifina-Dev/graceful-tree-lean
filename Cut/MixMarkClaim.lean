import Cut.MixRepairAssets
import Mathlib.Data.Finset.Card

/-!
Physical resources are labels and unsigned lengths. A single leaf
anchor reserves its own value on both lists so that a contact at
zero can be counted as part of the pending anchor.
-/

namespace Cut.MixMark

open MixRepair Finset

abbrev Resource := ℤ ⊕ ℤ

def claim (path : Bool) : Asset → Finset Resource
  | .anchor a b => if path then {.inl a,.inl b} else {.inl a,.inr a}
  | .label x => {.inl x}
  | .length d => {.inr d}

def useAll (path : Bool) (xs : List Asset) :=
  xs.toFinset.biUnion (claim path)

theorem mem_useAll {path : Bool} {xs : List Asset} {r : Resource} :
    r ∈ useAll path xs ↔ ∃ z ∈ xs, r ∈ claim path z := by
  simp [useAll]

theorem label {path : Bool} {x : ℤ} {z : Asset} :
    Sum.inl x ∈ claim path z ↔ x ∈ z.labels path := by
  cases path <;> cases z <;> simp [claim,Asset.labels]

theorem length {path : Bool} {x : ℤ} {z : Asset} (hx : x ∈ z.lengths) :
    Sum.inr x ∈ claim path z := by
  cases z <;> simp_all [claim,Asset.lengths]

theorem claim_size (path : Bool) (z : Asset) : (claim path z).card ≤ 2 := by
  cases path <;> cases z <;> simp only [claim,Bool.false_eq_true,if_false,if_true,
    card_singleton] <;> first | decide | exact (card_insert_le _ _).trans (by simp)

theorem use_size (path : Bool) (xs : List Asset) :
    (useAll path xs).card ≤ (xs.map (fun x => (claim path x).card)).sum := by
  induction xs with
  | nil => simp [useAll]
  | cons x xs ih =>
    have eq : useAll path (x :: xs) = claim path x ∪ useAll path xs := by
      ext
      simp [mem_useAll]
    rw [eq,List.map_cons,List.sum_cons]
    exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)

theorem row_size (path : Bool) (u : MixRepair.Row) :
    (useAll path (u.assets path)).card ≤ 7 := by
  apply (use_size path _).trans
  cases path <;> simp only [Row.assets,Bool.false_eq_true,if_false,if_true,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  · have := claim_size false (.anchor u.a u.a)
    simp only [claim,if_false,Bool.false_eq_true,card_singleton] at *
    omega
  have := claim_size true (.anchor u.a u.b)
  simp only [claim,if_true,card_singleton] at *
  omega

end Cut.MixMark
