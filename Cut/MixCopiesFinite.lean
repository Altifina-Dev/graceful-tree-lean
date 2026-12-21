import Cut.MixCopiesReady

/-! The supplier opening and the simultaneous placement for one
finite tree, with all thresholds stated before the sites are used. -/
namespace Cut.MixCopies
open G57 MixSupply Slice MixOpen MixClose MixInput Finset Filter
open scoped Classical
noncomputable section

open MixPlace (Bounds Applies)

universe v

variable {T : Tree.{v}} {B C H : Finset T.V} {g : T.V → ℤ}
    {L K k n d b A a c z t m : ℕ} {p : Fin k × (Fin k → Fin k)}

theorem copy_instance (lay : CopyLayouts.{v})
    (finish : Applies.{v} (40*A) (4*(k+1)) d c 0 z L (rosterFactor L (6*a)) t K m)
    (root : T.R.root ∈ B) (good : C ⊆ T.copies B)
    (sh : ∀ x ∈ C, T.shape x p)
    (owners : Concentration T C (T.size/m))
    (off : ∀ y, y ∉ B → T.G.degree y ≤ T.size/m)
    (h : LeafSites T B (C.image T.R.parent) (reserve T C) L K b H g)
    (parity : Parity T H d)
    (pos : 0 < A) (large : 40 ≤ C.card) (supply : T.size ≤ A*C.card)
    (scale : RosterScale T.size H.card L L d 0 c z (copyRate k) a t m)
    (cheap : 4*(A+d)*(1+2*k) ≤ a)
    (small : 4*A*K ≤ T.size) (tiny : 8*c*(K+K*K) ≤ T.size)
    (slow : 60*supplierGap L c*L^3 ≤ n)
    (stock : ∀ x ∈ C, n ≤ (T.down C (T.R.parent x)).card) :
    Graceful T.G := by
  let S := rowSize T.size a L
  let M := interior T.size S
  have within : S ≤ 3*rowSize T.size a L := by unfold S; omega
  have short := (scale.band.room le_rfl within).1
  obtain ⟨P,q,D,y,Y,op,sub,r⟩ :=
    copy_open (scale.supplier slow) h root good (enough pos supply cheap short) stock
  obtain ⟨mobile,f,V,reg,later,loss,pay,layouts⟩ :=
    prepare lay h op root good sh scale.even parity owners sub r pos large supply
      scale.short small ((Nat.mul_le_mul_right S cheap).trans short)
  obtain ⟨size,big⟩ := scale.length le_rfl within
  have limits : Bounds T.size M S L L (error (supplierGap L c) S H) (rosterIndex L S)
      d 0 P.card (∅ : Finset T.V).card (S*k+K) (S*k*(k+1)+K*K)
      (rosterFactor L (6*a)) c z := by
    intro ψ δ ε ep le pay₀ rate cash
    have v := scale.input ep le pay₀ rate cash le_rfl within
    exact v.copies (Nat.le_add_left _ _) tiny pay
  apply finish big (width_count large supply) scale.sites size (sound h.toSites op.frame op.old)
    (by simp) op.strip op.menu reg later loss limits layouts
  intro w Q model
  exact leaf_roster h reg model op.old off

#print axioms copy_instance
end
end Cut.MixCopies
