import Cut.MixCopiesOwners
import Cut.MixOpenLeafRegular
import Cut.MixInputRosterScale
import Cut.MixPlaceApplies

/-! A common tree shape gives the order used to pay for each
occupied copy. The same opening budget pays for a possible
parity component and leaves enough intact copies for all trades. -/
namespace Cut.MixCopies
open G57 MixSupply Slice MixOpen MixClose MixInput Finset Filter
open scoped Classical
noncomputable section

open MixPlace (Layouts Bounds Applies)

universe v

def CopyLayouts :=
  ∀ {T : Tree.{v}} {F : Board T} {H m U C : Finset T.V} {g : T.V → ℤ}
    {f : T.V → T.V} {L K k n l : ℕ} {p : Fin k × (Fin k → Fin k)},
    Regular F H m f false K → Sites T L H g → Set.EqOn F.p g H →
    T.R.root ∈ U → U ⊆ F.P → C ⊆ T.copies U → (∀ x ∈ C, T.shape x p) →
    Set.InjOn F.p F.P → Suppliers F C n → 9*l+1+(mᶜ).card ≤ C.card →
    Layouts F m f false L H.card (4*(k+1)) K l n

variable {T : Tree.{v}} {B C H P Y : Finset T.V} {g q : T.V → ℤ}
    {L K k n l d S M b e A : ℕ} {p : Fin k × (Fin k → Fin k)}
    {D : ℕ → Finset T.V} {y : ℕ → T.V → ℤ}

theorem opening_size (h : LeafSites T B (C.image T.R.parent) (reserve T C) L K b H g)
    (w : Frame T H P q 0 S M)
    (root : T.R.root ∈ B) (good : C ⊆ T.copies B)
    (size : ∀ x ∈ C, (T.subtree x).card ≤ k)
    (sub : Y ⊆ C) (r : Chosen T H P Y S D) :
    P.card ≤ H.card + S*k := by
  obtain ⟨place,_,_⟩ := copy_layer (Δ := 0) root (sub.trans good) h.hubs h.closed w.old r
  have few : (Y.biUnion T.subtree).card ≤ S*k := by
    rw [← r.size]
    exact card_biUnion_le_card_mul _ _ _ (fun x hx => size x (sub hx))
  exact (card_le_card place).trans ((card_union_le _ _).trans (Nat.add_le_add_left few _))

theorem prepare (lay : CopyLayouts.{v})
    (h : LeafSites T B (C.image T.R.parent) (reserve T C) L K b H g)
    (op : MixOpen.Opening T H P g q L 0 S M e D y)
    (root : T.R.root ∈ B) (good : C ⊆ T.copies B)
    (sh : ∀ x ∈ C, T.shape x p)
    (even : 2 ∣ L) (parity : Parity T H d)
    (owners : Concentration T C n) (sub : Y ⊆ C) (r : Chosen T H P Y S D)
    (pos : 0 < A) (large : 40 ≤ C.card) (supply : T.size ≤ A*C.card)
    (few : H.card ≤ S) (small : 4*A*K ≤ T.size)
    (charge : 4*(A+d)*(1+2*k)*S ≤ T.size) :
    let F : Board T := ⟨P,q⟩
    ∃ m f V, Regular F H m f false K ∧ Later F false 0 S 0 d D m ∅ V ∧
      Loss T P m (S*k+K) (S*k*(k+1)+K*K) ∧ P.card ≤ H.card + S*k ∧
      Layouts F m f false L H.card (4*(k+1)) K (C.card/20) n := by
  have size (x) (hx : x ∈ C) : (T.subtree x).card ≤ k := by
    obtain ⟨u,v⟩ := sh x hx
    rw [Render.size (e := u) (p := p) v]
  have pay := opening_size h op.frame root good size sub r
  obtain ⟨thin,rate⟩ := cost le_rfl charge few pay
  have low : d*(P.card+S*k) < T.size := by
    rw [Nat.mul_assoc] at rate
    have := T.size_pos
    omega
  obtain ⟨m,f,V,reg,later,loss,_⟩ := copy_regular h even op.frame op.old op.menu
    parity root good k size low sub r
  have many := survives pos large supply thin small (lost_mobile loss)
  exact ⟨m,f,V,reg,later,loss,pay,lay reg h.toSites op.old root (h.hubs.trans op.frame.old)
    good sh op.frame.labels (suppliers good h op.old owners) many⟩

#print axioms opening_size
#print axioms prepare
end
end Cut.MixCopies
