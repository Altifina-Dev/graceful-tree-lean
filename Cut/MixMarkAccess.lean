import Cut.MixMarkPositions

/-!
Numerical requests are either positive tests for an anchor or
negative tests for an ordinary entry. A label tests at most
two anchors. Each anchor occurs in at most four tests.
-/

namespace Cut.MixMark
open MixRepair MixMenu Finset
open scoped Classical
noncomputable section

def keys (path : Bool) (M : ℤ) : Asset → Finset Asset
  | .anchor a b => {.anchor a b}
  | .label j => {.label j,head path M j,head path M (j-gap M)}
  | .length j => {.length j,head path M j}

theorem keys_bound (path : Bool) (M : ℤ) :
    Bounded 4 (keys path M) := by
  constructor
  · intro a
    cases a with
    | anchor a b => simp [keys]
    | length j => exact (card_insert_le _ _).trans (by simp)
    | label j =>
      have s : ({head path M j,head path M (j-gap M)} : Finset Asset).card ≤ 2 :=
        (card_insert_le _ _).trans (by simp)
      exact (card_insert_le _ _).trans ((Nat.add_le_add_right s 1).trans (by decide))
  intro b
  let t := match b with
    | .anchor a c => ({Asset.anchor a c,Asset.label a,Asset.label (a + gap M),Asset.length a} : Finset Asset)
    | _ => {b}
  refine ⟨t,?_,?_⟩
  · cases b with
    | anchor a b =>
      let s := ({Asset.label (a+gap M),.length a} : Finset Asset)
      have small : s.card ≤ 2 := (card_insert_le _ _).trans (by simp)
      have le := card_insert_le (Asset.label a) s
      exact (card_insert_le _ _).trans (Nat.add_le_add_right
        (le.trans (Nat.add_le_add_right small 1)) 1)
    | _ => simp [t]
  intro a h
  cases a <;> cases b <;> simp [keys,head,t] at h ⊢ <;> first | tauto | omega

def accept (path : Bool) (M : ℤ) (zero : Bool) (s : Finset Asset) : Asset → Prop
  | .anchor a b => Asset.anchor a b ∈ s
  | .label j => Asset.label j ∉ s ∧ head path M j ∉ s ∧
      (path = true → head path M (j-gap M) ∉ s)
  | .length j => Asset.length j ∉ s ∧ (zero = true → head path M j ∉ s)

theorem local_accept {path zero : Bool} {M : ℤ} {s t : Finset Asset} {a : Asset}
    (eq : ∀ b ∈ keys path M a, b ∈ s ↔ b ∈ t) :
    accept path M zero s a ↔ accept path M zero t a := by
  cases a with
  | anchor a b => exact eq _ (by simp [keys])
  | label j =>
    rw [accept,accept,eq (.label j) (by simp [keys]),eq (head path M j) (by simp [keys]),
      eq (head path M (j-gap M)) (by simp [keys])]
  | length j =>
    rw [accept,accept,eq (.length j) (by simp [keys]),eq (head path M j) (by simp [keys])]

namespace Library
variable {path : Bool} {M K : ℤ} {r : ℕ} (p : Library path M K r)
    (c : Rates (width r))

def inspectAsset (a : Asset) := (keys path M a).biUnion (p.pool.store.book.tests c)

def permit (zero : Bool) (a : Asset) (x : p.State c) :=
  accept path M zero (p.pool.store.marked c x) a

theorem asset_bound : Bounded (4*influence (width r)) (p.inspectAsset c) :=
  (keys_bound path M).compose (p.pool.store.book.limited c)

theorem local_permit (zero : Bool) (a : Asset) :
    Uses (p.inspectAsset c a) (p.permit c zero a) := by
  intro x y g
  apply local_accept
  intro b hb
  rw [p.pool.store.mem_marked,p.pool.store.mem_marked]
  exact p.pool.store.book.local_mark c b x y fun i hi => g i (mem_biUnion.mpr ⟨b,hb,hi⟩)

#print axioms asset_bound
#print axioms local_permit

end Library
end
end Cut.MixMark
