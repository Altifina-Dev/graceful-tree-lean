import Cut.MixMenuRestrict
import Mathlib.Data.Fintype.Sigma

/-!
Each batch can be offered whole. For longer repair lists, offer
each individual entry as a separate alternative too. Using the
same extra probability throughout a batch preserves all column
marginals with one common weight.
-/

namespace Cut.MixMenu
open Finset
open scoped Classical
noncomputable section

structure Book (X Y R : Type*) (n : ℕ) [DecidableEq R] where
  goods : X → Finset Y
  claim : Y → Finset R
  need : ∀ y, (claim y).Nonempty
  count : ∀ x, (goods x).card ≤ n
  sparse : Bounded n (fun x => (goods x).biUnion claim)

namespace Book

variable {X Y R : Type*} {n : ℕ} [DecidableEq R] (p : Book X Y R n)

abbrev Atom := Σ x : X, Option ↥(p.goods x)

def whole (x : X) : p.Atom := ⟨x,none⟩
def one (x : X) (y : ↥(p.goods x)) : p.Atom := ⟨x,some y⟩

def issue (a : p.Atom) : Finset Y :=
  match a.2 with
  | none => p.goods a.1
  | some y => {y.val}

theorem subset (a : p.Atom) : p.issue a ⊆ p.goods a.1 := by
  rcases a with ⟨x,_|y⟩
  · exact Subset.rfl
  exact singleton_subset_iff.mpr y.property

def asks (a : p.Atom) := (p.issue a).biUnion p.claim

theorem asks_sub (a : p.Atom) : p.asks a ⊆ (p.goods a.1).biUnion p.claim := by
  intro i hi
  obtain ⟨y,hy,r⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨y,p.subset _ hy,r⟩

def fan (x : X) : Finset p.Atom :=
  univ.image (fun z : Option ↥(p.goods x) => (⟨x,z⟩ : p.Atom))

theorem fan_size (x : X) : (p.fan x).card ≤ n+1 := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_option,Fintype.card_coe]
  exact Nat.add_le_add_right (p.count x) 1

theorem fan_mem (a : p.Atom) : a ∈ p.fan a.1 :=
  mem_image.mpr ⟨a.2,mem_univ _,rfl⟩

theorem scope : Bounded (n*(n+1)) p.asks := by
  constructor
  · intro a
    exact ((card_le_card (p.asks_sub a)).trans (p.sparse.size _)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  intro i
  obtain ⟨s,h,g⟩ := p.sparse.cover i
  refine ⟨s.biUnion p.fan,(card_biUnion_le_card_mul _ _ _
    (fun x _ => p.fan_size x)).trans (Nat.mul_le_mul_right _ h),?_⟩
  exact fun a r => mem_biUnion.mpr ⟨a.1,g _ (p.asks_sub a r),p.fan_mem a⟩

variable [Fintype X]

theorem size : Fintype.card p.Atom ≤ Fintype.card X*(n+1) := by
  have full : (univ : Finset p.Atom) ⊆ univ.biUnion p.fan :=
    fun a _ => mem_biUnion.mpr ⟨a.1,mem_univ _,p.fan_mem a⟩
  simpa only [card_univ] using
    (card_le_card full).trans (card_biUnion_le_card_mul _ _ _ (fun x _ => p.fan_size x))

#print axioms scope
#print axioms size

end Book
end
end Cut.MixMenu
