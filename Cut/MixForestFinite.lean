import Cut.MixForestBudget

/-!
Insert the longest edges, remove the two layers and the optional
parity vertex, then apply the common component construction.
The supply hypothesis only asks to withstand a bounded loss of
vertices in the three separated sets.
-/

namespace Cut.MixForest
open G57 MixSupply MixClose MixOpen MixPlace MixInput Slice Finset Filter
open scoped Classical
noncomputable section

universe v

variable {T : Tree.{v}} {H F B : Finset T.V} {p : T.V → ℤ}
    {L G D d c z a t K m r g bias u : ℕ}

def Supply (T : Tree) (g bias : ℕ) :=
  ∀ {H : Finset T.V} {p : T.V → ℤ} {L K : ℕ} {F : Board T} {W : Finset T.V}
      {f : T.V → T.V} (n : ℕ), Regular F H W f false K → Sites T L H p →
    Set.EqOn F.p p H → Set.InjOn F.p F.P → 4*(T.size/g) + (Wᶜ).card ≤ 6*(T.size/g) →
    Layouts F W f false L H.card bias K (T.size/g) n

set_option maxHeartbeats 850000 in
theorem finite (go : Applies.{v} (2*g) bias d c D z L (rosterFactor L (6*a)) t K m)
    (root : T.R.root ∈ B) (h : LeafSites T B {T.R.root} univ L K u H p)
    (par : Parity T H d) (off : ∀ y, y ∉ B → T.G.degree y ≤ T.size/m)
    (v : RosterScale T.size H.card L G d D c z (forestRate D) a t m)
    (routes : T.Routes B (10000*G) L D F) (many : T.size ≤ r*F.card) (rate : 2*r ≤ a)
    (gp : 0 < g) (order : T.size ≤ 2*g*(T.size/g)) (plenty : Supply T g bias)
    (pay : g*forestRate D ≤ a) (reserve : 2*d*forestRate D ≤ a)
    (small : 8*c*(K+K*K) ≤ T.size) (last : g*K ≤ T.size) : Graceful T.G := by
  obtain ⟨S,P,q,A,y,J,lo,hi,old,frame,sp,menu,guard,fringe,closed,near,place,placed⟩ :=
    forest_open (h.hubs root) h.toSites routes v.grid (v.cp.trans_le v.space)
      (lanes v.band rate many v.short) v.track.1 v.track.2
  have lower : rowSize T.size a L ≤ S := le_trans (Nat.le_mul_of_pos_left _ (by decide)) lo
  have upper : S ≤ 3*rowSize T.size a L := hi
  have j : J.card ≤ 3*S*(D+1)^2 :=
    fringe.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 lower))
  have cap := budget (v.short.trans lower) placed j
  have room := parity (v.band.room lower upper).1 cap reserve T.size_pos
  obtain ⟨W,f,V,reg,later,loss⟩ :=
    forest_regular h v.even frame old menu (dvd_mul_of_dvd_left v.even _) par room
      guard (le_refl J.card) closed near place
  have count := enough gp loss cap (v.portion gp pay upper) last
  have result := plenty (T.size/m) reg h.toSites old frame.labels count
  obtain ⟨size,big⟩ := v.length lower upper
  refine go big (F := ⟨P,q⟩) order v.sites size (site_sound h.toSites old frame)
    (by simp) sp menu reg later loss (bounds v lower upper small placed j) result ?_
  intro w P₀ model
  exact leaf_roster h reg model old off

#print axioms finite

end
end Cut.MixForest
