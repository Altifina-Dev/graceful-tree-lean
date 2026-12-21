import Cut.MixMarkCertificate
import Cut.MixGroupGrid

/-!
Numerical requests are represented by their actual assets. The
first coordinate of a pending anchor determines the second. There
are at most three times as many numbers as local labels, regardless
of the set of available windows.
-/

namespace Cut.MixSelect
open MixMark MixRepair MixMenu Finset
open scoped Classical
noncomputable section

def numbers (path : Bool) (M : ℕ) :=
  let s := Icc (0:ℤ) M
  s.image Asset.label ∪ s.image Asset.length ∪ s.image (head path M)

abbrev Number (path : Bool) (M : ℕ) := ↥(numbers path M)

abbrev Object (C : Type*) (path : Bool) (M : ℕ) := C ⊕ Number path M

variable {path : Bool} {M : ℕ} {a : Asset} {j : ℤ}

theorem mem_numbers : a ∈ numbers path M ↔
    (∃ x : ℤ, 0 ≤ x ∧ x ≤ M ∧ (a = .label x ∨ a = .length x ∨ a = head path M x)) := by
  simp only [numbers,mem_union,mem_image,mem_Icc]
  constructor
  · rintro ((⟨x,⟨l,u⟩,rfl⟩|⟨x,⟨l,u⟩,rfl⟩)|⟨x,⟨l,u⟩,rfl⟩) <;>
      exact ⟨x,l,u,by tauto⟩
  rintro ⟨x,l,u,rfl|rfl|rfl⟩
  · exact .inl (.inl ⟨x,⟨l,u⟩,rfl⟩)
  · exact .inl (.inr ⟨x,⟨l,u⟩,rfl⟩)
  exact .inr ⟨x,⟨l,u⟩,rfl⟩

theorem numbers_card (path : Bool) (M : ℕ) :
    Fintype.card (Number path M) ≤ 3*(M+1) := by
  rw [Fintype.card_coe]
  unfold numbers
  have b : (Icc (0:ℤ) M).card = M+1 := by rw [Int.card_Icc]; omega
  refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) card_image_le).trans ?_)
  refine (Nat.add_le_add_right (Nat.add_le_add card_image_le card_image_le) _).trans ?_
  rw [b]
  omega

def number (path : Bool) (M : ℕ) (a : Asset) : Number path M :=
  if h : a ∈ numbers path M then ⟨a,h⟩
  else ⟨.label 0,mem_numbers.mpr ⟨0,le_rfl,by positivity,.inl rfl⟩⟩

theorem value_number (m : a ∈ numbers path M) : (number path M a).val = a := by
  simp [number,m]

def assetValue : Asset → ℤ
  | .anchor x _ | .label x | .length x => x

def reading {C : Type*} : Object C path M → ℤ
  | .inl _ => 0
  | .inr a => assetValue a.val

theorem restrict_bound {X Y : Type*} {n : ℕ} {u : X → Finset Y}
    (h : Bounded n u) (s : Finset X) : Bounded n (fun x : ↥s => u x.val) := by
  refine ⟨fun x => h.size x.val,?_⟩
  intro i
  obtain ⟨t,a,b⟩ := h.cover i
  let v := univ.filter (fun x : ↥s => x.val ∈ t)
  refine ⟨v,?_,fun x m => mem_filter.mpr ⟨mem_univ _,b _ m⟩⟩
  rw [← card_image_of_injective v Subtype.val_injective]
  exact (card_le_card (image_subset_iff.mpr fun _ m => (mem_filter.mp m).2)).trans a

namespace LibraryAccess
variable {r : ℕ} {K : ℤ} (p : Library path M K r)
    (c : Rates (width r)) (C : Type*) (zero : Bool)

def book : Menu (Object C path M) (p.pool.store.book.Coord c) (Option p.pool.store.book.Atom) where
  laws := p.menu c
  ready := Sum.elim (fun _ _ => True) (fun a => p.permit c zero a.val)
  test := Sum.elim (fun _ => ∅) (fun a => p.inspectAsset c a.val)
  uses := by
    rintro (v|a)
    · exact fun _ _ _ => Iff.rfl
    exact p.local_permit c zero a.val

theorem bounded : Bounded (4*influence (width r)) (book p c C zero).test := by
  have none : Bounded 0 (fun _ : C => (∅ : Finset (p.pool.store.book.Coord c))) := by
    exact ⟨fun _ => le_rfl,fun _ => ⟨∅,le_rfl,by simp⟩⟩
  rw [← Nat.zero_add (4*influence (width r))]
  exact none.either (restrict_bound (p.asset_bound c) (numbers path M))

theorem objects (v : C) : (book p c C zero).chance (.inl v) = 1 := by
  change prob (Pick.menus (p.menu c)) (fun _ => True) = 1
  simp [prob]

theorem chance (a : Number path M) :
    (book p c C zero).chance (.inr a) = p.fractionFree c zero a.val := rfl

#print axioms bounded
#print axioms chance

end LibraryAccess
end
end Cut.MixSelect
