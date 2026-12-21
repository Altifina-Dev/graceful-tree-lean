import Cut.MixMarkClaim
import Cut.MixMenuWhole

/-!
A batch consists either of an entire packet or of one ordinary
row with a designated entry. Its resources are the union of
the claims of all its assets.
-/

namespace Cut.MixMark
open MixRepair MixMenu Finset
open scoped Classical
noncomputable section

theorem claim_nonempty (path : Bool) (z : Asset) : (claim path z).Nonempty := by
  cases path <;> cases z <;> simp [claim]

theorem asset_count (path : Bool) (z : Row) : (z.assets path).length ≤ 6 := by
  cases path <;> simp [Row.assets]

theorem inventory_count (path : Bool) (xs : List Row) :
    (inventory path xs).length ≤ xs.length*6 := by
  induction xs with
  | nil => simp [inventory]
  | cons x xs ih =>
    rw [inventory,List.flatMap_cons,List.length_append,List.length_cons]
    have := asset_count path x
    unfold inventory at ih
    omega

theorem use_count (path : Bool) (xs : List Row) :
    (useAll path (inventory path xs)).card ≤ xs.length*7 := by
  induction xs with
  | nil => simp [useAll,inventory]
  | cons x xs ih =>
    have e : useAll path (inventory path (x :: xs)) =
        useAll path (x.assets path) ∪ useAll path (inventory path xs) := by
      ext
      simp [mem_useAll,inventory,or_and_right,exists_or]
    rw [e,List.length_cons]
    apply (card_union_le _ _).trans
    have := row_size path x
    omega

structure Store (path : Bool) (X : Type*) (d : ℕ) where
  rows : X → List Row
  size : ∀ i, (rows i).length ≤ 12
  incidence : Bounded d (fun i => useAll path (inventory path (rows i)))

namespace Store

variable {X : Type*} {path : Bool} {d : ℕ} (p : Store path X d)

def assets (i : X) := inventory path (p.rows i)

def volume (d : ℕ) := 72+d

def book : Book X Asset Resource (volume d) where
  goods i := (p.assets i).toFinset
  claim := claim path
  need := claim_nonempty path
  count i := by
    have := inventory_count path (p.rows i)
    have := p.size i
    exact (List.toFinset_card_le _).trans (by unfold assets volume; omega)
  sparse := p.incidence.larger (Nat.le_add_left _ _)

theorem required (i : X) : p.book.needAll i = useAll path (p.assets i) := rfl

variable [Fintype X] (c : Rates (volume d))

theorem expectation (y : Asset) :
    prob (Pick.menus (p.book.laws c)) (p.book.marked c y) =
      (c.θ+c.ψ) * ∑ i : X, hit (y ∈ p.assets i) := by
  refine (rekey (p.book.mark_prob c y)).trans ?_
  apply congrArg ((c.θ+c.ψ) * ·)
  exact sum_congr rfl fun _ _ => congrArg hit (propext List.mem_toFinset)

theorem scarce (y : Asset) : prob (Pick.menus (p.book.laws c)) (p.book.marked c y) ≤
    (c.θ+c.ψ)*(volume d) :=
  (rekey (p.book.mark_prob c y)).trans_le (p.book.thin c y)

#print axioms expectation
#print axioms scarce

end Store
end
end Cut.MixMark
