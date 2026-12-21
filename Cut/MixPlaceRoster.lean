import Cut.MixPlaceLoss
import Cut.MixSelectCut

/-!
Use the full priority weights for the cutoff. They may include
neighbors that never participate in a contact. This permits the
choice of cutoff before constructing the proposal law.
-/

namespace Cut.MixPlace
open MixWeight MixSelect MixRepair MixOpen Finset
open scoped Classical
noncomputable section

variable {V J C W Z : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
    {M B N L D b n t : ℕ} (P : Plan V J C W path)

def atLabel (a : ℤ) := univ.filter (fun x => Edge.contact x a ∈ P.s)

def firsts (a : ℤ) := univ.filter (fun w => Edge.contact (P.first w) a ∈ P.s)

def Sparse (zero : Bool) (n : ℕ) :=
  zero = false → ∀ a, (firsts P a).card ≤ n

structure Roster (P : Plan V J C W path) (Z : Type*) (N L : ℕ) where
  A : Finset Z
  w : Z → ℕ
  p : Z → ℤ
  positive : 0 < N
  total : ∑ v ∈ A, w v ≤ 2*N
  earlyOrder : Priority A w L p
  simple : Set.InjOn p A
  low : ∀ v ∈ A, 0 ≤ p v
  contacts : ∀ v ∈ A, (atLabel P (p v)).card ≤ w v

namespace Roster

variable {P} (f : Roster P Z N L)

def picked (D : ℕ) := listed f.A f.w N D

def medium (D b : ℕ) := MixSelect.drop f.A f.w N D b

def tiny (n : ℕ) := ∀ a, (∀ v ∈ f.A, a ≠ f.p v) → (atLabel P a).card ≤ n

def offset (D : ℕ) (v : ↥(f.picked D)) := f.p v

theorem count (D : ℕ) : Fintype.card ↥(f.picked D) ≤ 2*D := by
  rw [Fintype.card_coe]
  exact listed_size f.positive f.total D

theorem mem {v : Z} (m : v ∈ f.picked D) : v ∈ f.A := (mem_filter.mp m).1

theorem inj (D : ℕ) : Function.Injective (f.offset D) :=
  fun i j h => Subtype.ext (f.simple (f.mem i.property) (f.mem j.property) h)

def width (L D : ℕ) := (MixOpen.cap L (2*D)).toNat

theorem early (v : ↥(f.picked D)) :
    0 ≤ f.offset D v ∧ f.offset D v ≤ width L D := by
  refine ⟨f.low _ (f.mem v.property),?_⟩
  have le : f.p v ≤ MixOpen.cap L (2*D) :=
    listed_early f.positive f.total (fun _ _ => le_rfl) f.earlyOrder v.property
  apply le.trans
  unfold width
  omega

variable [DecidableEq C]

def banned (D b : ℕ) :=
  (f.medium D b).biUnion fun v => (atLabel P (f.p v)).image P.L.comp

theorem budget (D b : ℕ) : (f.banned D b).card ≤ ∑ v ∈ f.medium D b, f.w v := by
  refine card_biUnion_le.trans (sum_le_sum fun v hv => card_image_le.trans (f.contacts _ ?_))
  exact (mem_filter.mp (mem_filter.mp hv).1).1

theorem rare (off : f.tiny n) (room : N ≤ b*(n+1)) (x : V) (a : ℤ)
    (arc : Edge.contact x a ∈ P.s) (m : P.L.comp x ∉ f.banned D b)
    (un : ∀ v, a ≠ f.offset D v) : (atLabel P a).card ≤ n := by
  by_cases seen : ∃ v ∈ f.A, a = f.p v
  · obtain ⟨v,hv,rfl⟩ := seen
    have low : v ∉ f.picked D := fun h => un ⟨v,h⟩ rfl
    have stay : v ∉ f.medium D b := fun h => m (mem_biUnion.mpr
      ⟨v,h,mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,arc⟩,rfl⟩⟩)
    exact (f.contacts _ hv).trans (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left
      ((unlisted hv low stay).trans_le room)))
  exact off a (fun v hv h => seen ⟨v,hv,h⟩)

#print axioms budget
#print axioms rare

end Roster
end
end Cut.MixPlace
