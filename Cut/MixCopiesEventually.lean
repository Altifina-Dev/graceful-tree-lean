import Cut.MixCopiesFinite
import Cut.MixPlaceInstances

/-! Choose the accuracy for a fixed copy density and a fixed
degree cutoff for parity. The site threshold is set before
bounding component orders. Only the order and contact thresholds
need to vary with that bound. -/
namespace Cut.MixCopies
open G57 MixSupply Slice MixOpen MixClose MixInput Finset Filter
open scoped Classical
noncomputable section


universe v

theorem copies_of (lay : CopyLayouts.{v}) {T : Family.{v}} {B : Sets T}
    (x : Mixed T) (h : Hubs T B) (s : Copies T B) : Solved T := by
  obtain ⟨C,k,p,n,_,many,grow,good,owners⟩ := s.supply
  obtain ⟨b,supply⟩ := many
  let A := b+1
  have pos : 0 < A := Nat.succ_pos _
  obtain ⟨E,d,pool,even⟩ := parity_pool x
  obtain ⟨c,cp,next⟩ := MixPlace.instances.{v} (40*A) (4*(k+1)) d
  obtain ⟨z,_,place⟩ := next 0
  let L := width c
  let a := ratio A d k c z
  obtain ⟨grid,twice,space⟩ := widths c
  obtain ⟨_,cost,cheap⟩ := ratios A d k c z
  obtain ⟨t,_,last⟩ := place L (rosterFactor L (6*a))
  have ok : ∀ i, ∀ u ∈ C i, u ∈ (T i).copies (B i) ∧ (T i).shape u p :=
    fun i u e => ⟨(good i u e).1,(good i u e).2.1⟩
  have linear : Linear (orders T) (counts C) := ⟨b,supply⟩
  obtain ⟨K,_,sites⟩ := protected_sites x h linear ok pool even
    (show 0 < L by unfold L; omega) (sparsity a L c t)
  obtain ⟨m,mp,finish⟩ := last K
  have size := x.grows (cutoff a L c d K A m)
  have contact := (h.degree_div x.grows mp).and (concentration owners mp)
  have stock := grow (60*mesh L c*L^3)
  refine (((supply.and (linear.grows x.grows 40)).and (sites.and size)).and
    (contact.and stock)).mono ?_
  rintro i ⟨⟨⟨bound,large⟩,⟨H,g,site,parity⟩,big⟩,⟨off,owner⟩,slow⟩
  have room : (T i).size ≤ A*(C i).card :=
    bound.trans (Nat.mul_le_mul_right _ (Nat.le_succ b))
  change cutoff a L c d K A m ≤ (T i).size at big
  unfold cutoff at big
  have few : needSites a L c t * H.card ≤ (T i).size := by
    rw [needSites,Nat.add_comm]
    exact site.few.le
  have scale : RosterScale (T i).size H.card L L d 0 c z (copyRate k) a t m :=
    roster_scale grid twice space cp pool.2.1 cost (by unfold needSize; omega) few
  exact copy_instance lay finish (h.root i) (fun _ hx => (good i _ hx).1)
    (fun _ hx => (good i _ hx).2.1) owner off site parity pos large room scale cheap
    (by omega) (by omega) slow (fun _ hx => (good i _ hx).2.2)

#print axioms copies_of
end
end Cut.MixCopies
