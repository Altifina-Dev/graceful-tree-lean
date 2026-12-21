import Cut.MixWeightReady
import Cut.MixPlaceLinked

/-! A numerical edge has two ordered endpoints, with the mobile
endpoint listed first at a contact. The child in the rooted
tree may occur in either position. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical


namespace Census
open G57 MixSupply Slice MixOpen MixClose MixPlace

variable {T : Tree} {F : Board T} {H m : Finset T.V} {f : T.V → T.V}
    {path : Bool} {w n K X S M : ℕ} {Q : Core ↥m (Option T.V) T.V (Fin w) path}
    {g h : Edge ↥m} {x y u v : T.V}

def ends (F : Board T) : Edge ↥m → T.V → T.V → Prop
  | .mobile a b, x, y => a.val = x ∧ b.val = y
  | .contact a j, x, y => a.val = x ∧ y ∈ F.P ∧ F.p y = j

def witnesses (F : Board T) (x : T.V) (g : Edge ↥m) :=
  ends F g x (T.R.parent x) ∨ ends F g (T.R.parent x) x

theorem endpoints (s : F.Sound X S M) (a : ends F g x y) (b : ends F g u v) :
    x = u ∧ y = v := by
  cases g with
  | mobile _ _ => exact ⟨a.1.symm.trans b.1,a.2.symm.trans b.2⟩
  | contact _ _ =>
    exact ⟨a.1.symm.trans b.1,s.1.labels a.2.1 b.2.1 (a.2.2.trans b.2.2.symm)⟩

theorem same_child (s : F.Sound X S M)
    (hx : x ∈ regularEdges T F.P m) (hy : y ∈ regularEdges T F.P m)
    (a : witnesses F x g) (b : witnesses F y g) : x = y := by
  have t := T.R.fall x (mem_arcs.mp (mem_sdiff.mp hx).1).2.1
  have r := T.R.fall y (mem_arcs.mp (mem_sdiff.mp hy).1).2.1
  rcases a with a|a <;> rcases b with b|b
  · exact (endpoints s a b).1
  · have e := endpoints s a b
    rw [e.2] at t
    rw [← e.1] at r
    exact (r.not_ge t.le).elim
  · have e := endpoints s a b
    rw [e.1] at t
    rw [← e.2] at r
    exact (r.not_ge t.le).elim
  exact (endpoints s a b).2

theorem ordered (r : Regular F H m f path K)
    (a : ends F g x y) (b : ends F h x y) : g = h := by
  rcases g with ⟨i,j⟩|⟨i,j⟩ <;> rcases h with ⟨k,l⟩|⟨k,l⟩
  · exact congrArg₂ Edge.mobile (Subtype.ext (a.1.trans b.1.symm))
      (Subtype.ext (a.2.trans b.2.symm))
  · exact (disjoint_left.mp r.away j.property (a.2.symm ▸ b.2.1)).elim
  · exact (disjoint_left.mp r.away l.property (b.2.symm ▸ a.2.1)).elim
  exact congrArg₂ Edge.contact (Subtype.ext (a.1.trans b.1.symm)) (a.2.2.symm.trans b.2.2)

theorem reversed (r : Regular F H m f path K) (mg : g ∈ Q.s) (mh : h ∈ Q.s)
    (a : ends F g x y) (b : ends F h y x) : False := by
  rcases g with ⟨i,j⟩|⟨i,j⟩ <;> rcases h with ⟨k,l⟩|⟨k,l⟩
  · have t : k = j := Subtype.ext (b.1.trans a.2.symm)
    have u : l = i := Subtype.ext (b.2.trans a.1.symm)
    rw [t,u] at mh
    exact Q.shape.oriented i j mg mh
  · exact disjoint_left.mp r.away i.property (a.1.symm ▸ b.2.1)
  · exact disjoint_left.mp r.away k.property (b.1.symm ▸ a.2.1)
  exact disjoint_left.mp r.away k.property (b.1.symm ▸ a.2.1)

theorem same_edge (r : Regular F H m f path K) (mg : g ∈ Q.s) (mh : h ∈ Q.s)
    (a : witnesses F x g) (b : witnesses F x h) : g = h := by
  rcases a with a|a <;> rcases b with b|b
  · exact ordered r a b
  · exact (reversed r mg mh a b).elim
  · exact (reversed r mg mh a b).elim
  exact ordered r a b

#print axioms same_edge
#print axioms same_child
end Census

end Cut.MixWeight
