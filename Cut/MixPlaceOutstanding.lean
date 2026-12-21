import Cut.MixPlaceRoster

/-!
Large sites can still have a request left over when a window is
pending. Only its first vertex can have a contact. At a sole
supplier the anchor has already paid for this edge.
-/

namespace Cut.MixPlace
open MixWeight MixSelect MixRepair MixOpen Finset
open scoped Classical
noncomputable section

variable {V J C W Z : Type*} [Fintype V] [DecidableEq V] [Fintype W] {path : Bool}
    {M B N L D b n t : ℕ} (P : Plan V J C W path)

def exceptional (zero : Bool) (n : ℕ) (a : ℤ) :=
  if (atLabel P a).card ≤ n then atLabel P a else
  if zero then ∅ else (firsts P a).image P.first

variable {P} {zero : Bool}

theorem exceptional_count (s : Sparse P zero n) (a : ℤ) : (exceptional P zero n a).card ≤ n := by
  unfold exceptional
  split
  · assumption
  cases zero
  · exact card_image_le.trans (s rfl a)
  simp

theorem pending_contact {z : Result V W} {x : V} {a : ℤ} (arc : Edge.contact x a ∈ P.s)
    (h : P.U.Held z.pending x) : ∃ w, P.first w = x ∧ z.pending w = true := by
  obtain ⟨w,i,rfl,m⟩ := h
  have g : ¬(path = true ∨ i.val = 1) := by
    intro r
    have e := mem_contactsAt.mpr arc
    rw [P.order.free w i r] at e
    simp at e
  have lim : i.val < MixWeight.arity path := i.isLt
  have eq : Reserve.first path = i := by
    apply Fin.ext
    change 0 = i.val
    have h : path = false := Bool.eq_false_iff.mpr (fun e => g (.inl e))
    have nt : i.val ≠ 1 := fun e => g (.inr e)
    have size : MixWeight.arity path = 2 := by rw [h]; rfl
    omega
  exact ⟨w,congrArg (P.U.slot w) eq,m⟩

theorem left_over (b : zero = true → P.Bundled) (n : ℕ)
    (z : Result V W) (x : V) (a : ℤ) (arc : Edge.contact x a ∈ P.s)
    (h : P.U.Held z.pending x) (fee : billed P zero z (.contact x a)) :
    x ∈ exceptional P zero n a := by
  obtain ⟨w,rfl,m⟩ := pending_contact arc h
  unfold exceptional
  split
  · exact mem_filter.mpr ⟨mem_univ _,arc⟩
  split
  · rename_i e
    have eq : a = 0 := card_le_one.mp (P.order.contact _) _
      (mem_contactsAt.mpr arc) _ (mem_contactsAt.mpr (b e w))
    subst a
    exact False.elim (fee.2 ⟨e,w,rfl,m⟩)
  exact mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,arc⟩,rfl⟩

#print axioms pending_contact
#print axioms left_over

end
end Cut.MixPlace
