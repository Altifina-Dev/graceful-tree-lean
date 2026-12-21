import Cut.MixPlaceLinked

/-!
Charge a mobile edge to its child in the original rooting, even
when an exchange requires listing the parent first. A vertex is
charged at most once that way, and at most once for its contact.
-/

namespace Cut.MixPlace.Linked
open G57 MixSupply Slice MixWeight MixClose MixOpen Finset
open scoped Classical
noncomputable section

variable {T : Tree} {F : Board T} {H m : Finset T.V} {f : T.V → T.V}
    {path : Bool} {w n K : ℕ} {Q : Core ↥m (Option T.V) T.V (Fin w) path}

def index (T : Tree) {m : Finset T.V} : Edge ↥m → Bool × T.V
  | .mobile x y => (false,child T.R x.val y.val)
  | .contact x _ => (true,x.val)

variable (h : Linked F f Q n)
include h

theorem child_end {x y : ↥m} (g : Edge.mobile x y ∈ Q.s) :
    (child T.R x.val y.val = x.val ∧ T.R.parent x.val = y.val) ∨
    (child T.R x.val y.val = y.val ∧ T.R.parent y.val = x.val) :=
  child_choice (by rw [T.based.graph]; exact (h.mobile x y).mp (.inl g))

theorem different {x y a b : ↥m} (g : Edge.mobile x y ∈ Q.s)
    (j : Edge.mobile a b ∈ Q.s) (e : child T.R x.val y.val = child T.R a.val b.val) :
    Edge.mobile x y = Edge.mobile a b := by
  rcases h.child_end g with ⟨p,v⟩|⟨p,v⟩ <;> rcases h.child_end j with ⟨q,z⟩|⟨q,z⟩
  · have eq : x = a := Subtype.ext (p.symm.trans (e.trans q))
    subst a
    rw [show y = b from Subtype.ext (v.symm.trans z)]
  · have eq : x = b := Subtype.ext (p.symm.trans (e.trans q))
    subst b
    rw [show a = y from Subtype.ext (z.symm.trans v)] at j
    exact False.elim (Q.shape.oriented _ _ g j)
  · have eq : y = a := Subtype.ext (p.symm.trans (e.trans q))
    subst a
    rw [show b = x from Subtype.ext (z.symm.trans v)] at j
    exact False.elim (Q.shape.oriented _ _ g j)
  have eq : y = b := Subtype.ext (p.symm.trans (e.trans q))
  subst b
  rw [show x = a from Subtype.ext (v.symm.trans z)]

theorem distinct : Set.InjOn (index T (m := m)) (Q.s : Set _) := by
  rintro (⟨x,y⟩|⟨x,u⟩) g (⟨a,b⟩|⟨a,v⟩) j e
  · exact h.different g j (congrArg Prod.snd e)
  · simp [index] at e
  · simp [index] at e
  have eq : x = a := Subtype.ext (congrArg Prod.snd e)
  subst a
  have uv : u = v := card_le_one.mp (Q.order.contact x)
    _ (mem_contactsAt.mpr g) _ (mem_contactsAt.mpr j)
  rw [uv]

#print axioms distinct

end
end Cut.MixPlace.Linked
