import Cut.MixPlaceShare
import Cut.MixWeightTraces

/-!
Give each numerical request a witness. For a group use the label
of the contact, and for an anchor use its first label. Distinct
requests cannot have the same witness, since the witness determines
an entry that belongs to the decoded request.
-/

namespace Cut.MixPlace
open MixWeight MixSelect MixRepair Finset
open MixMenu (prob)
open scoped Classical
noncomputable section

variable {V J C W S : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
    [Fintype S] {M B : ℕ} {P : Plan V J C W path}

def item (P : Plan V J C W path) (M : ℕ) (z : Result V W) : V ⊕ Edge V → Asset
  | .inl x => if P.U.Held z.pending x then MixMark.head path M (z.label x)
      else .label (z.label x)
  | .inr g => .length (g.read z.label)

namespace Setting

variable (s : Setting P S M B) [DecidableEq C]

abbrev Obj := Order.Request C path M B s.site

def value : s.Obj → ℤ
  | .inl v => reading v
  | .inr g => g.y

def Numeric : s.Obj → Prop
  | .inl (.inl _) => False
  | _ => True

def entry {C : Type*} {path : Bool} {M : ℕ} (a : Asset) : Object C path M := .inr (number path M a)

def Witness (i : C) (z : Result V W) (o : s.Obj) (t : V ⊕ Edge V) :=
  t ∈ P.traces i ∧ P.shows t (s.value o) z ∧
  entry (item P M z t) ∈ Order.get s.positive o ∧
  ∀ g, t = .inr g → billed P s.zero z g ∧
    Asset.length (g.read z.label) ∈ (order P s.site M B s.zero i z).left

variable {i : C} {z : Result V W}

omit [DecidableEq C] in
theorem individual_witness {a : Number path M}
    (h : a.val ∈ (order P s.site M B s.zero i z).left) :
    ∃ t, s.Witness i z (.inl (.inr a)) t := by
  have req : a.val ∈ need P M s.zero i z := (mem_sdiff.mp h).1
  have e : entry (C := C) (path := path) (M := M) a.val =
      Sum.inr a := congrArg Sum.inr (Subtype.ext (value_number a.property))
  obtain ⟨j,_,_,eq|eq|eq⟩ := mem_numbers.mp a.property
  · rw [eq] at req
    obtain ⟨x,b,v⟩ := (mem_label P).mp req
    refine ⟨.inl x,P.mem_left.mpr (P.mem_block.mp b),?_,?_,by simp⟩
    · change P.indexEvent x (assetValue a.val) z
      rw [eq]
      exact P.label_index v
    refine mem_singleton.mpr ?_
    rw [item,if_neg v.1,v.2,← eq,e]
  · rw [eq] at req
    obtain ⟨g,b,v,d⟩ := (mem_fee P).mp req
    refine ⟨.inr g,P.mem_right.mpr (P.mem_arcs.mp b),?_,?_,?_⟩
    · change P.edgeEvent g (assetValue a.val) z
      rw [eq]
      exact v
    · refine mem_singleton.mpr ?_
      rw [item,v.2,← eq,e]
    rintro g' e'
    obtain rfl := Sum.inr.inj e'
    refine ⟨⟨v.1,d⟩,?_⟩
    rwa [v.2,← eq]
  rw [eq] at req
  obtain ⟨w,b,v⟩ := (mem_anchor P).mp req
  refine ⟨.inl (P.first w),P.mem_left.mpr (P.mem_windows.mp b),?_,?_,by simp⟩
  · change P.indexEvent _ (assetValue a.val) z
    rw [eq]
    exact P.pending_index v
  refine mem_singleton.mpr ?_
  rw [item,if_pos ((P.first_held _ _).mpr v.1),v.2,← eq,e]

omit [DecidableEq C] in
theorem group_witness (g : Group M B s.site) (m : buy P s.site i z g) :
    ∃ t, s.Witness i z (.inr g) t := by
  obtain ⟨x,b,_,v⟩ := m
  refine ⟨.inl x,P.mem_left.mpr (P.mem_block.mp b),P.label_index v,?_,by simp⟩
  rw [item,if_neg v.1,v.2]
  exact mem_insert_self _ _

theorem witness {o : s.Obj} (num : s.Numeric o)
    (valid : (order P s.site M B s.zero i z).Valid path)
    (m : o ∈ (order P s.site M B s.zero i z).pack path) : ∃ t, s.Witness i z o t := by
  rcases o with (v|a)|g
  · exact False.elim num
  · exact s.individual_witness (((order P s.site M B s.zero i z).mem_label valid).mp m)
  exact s.group_witness g ((mem_buy P s.site).mp ((Order.mem_site _ _).mp m))

#print axioms witness

end Setting
end
end Cut.MixPlace
