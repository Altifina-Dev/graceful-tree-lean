import Cut.MixOpenPaths

/-!
Numerical hypotheses for the supplier openings. The minimum
group size m need only exceed the displayed fixed threshold.
The user of the opening may choose D as large as needed after L.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

structure Room {V : Type*} (H : Finset V) (L S M D m : ℕ) : Prop where
  big : 1024 ≤ L
  even : 2 ∣ L
  grow : 100000*L ≤ D
  wide : 6*S < M
  slow : 60*D*L^3 ≤ m
  tiny : 100000*L^3*(H.card+1) ≤ S

variable {T : Tree} {H C B : Finset T.V} {p : T.V → ℤ}
    {L S M D m K d : ℕ}

theorem Room.threshold (a : Room H L S M D m) :
    100000*L ≤ S ∧ H.card ≤ S/(100000*L) ∧ 100*(L^3*H.card)+40 ≤ S := by
  have large := a.big
  have le : L ≤ L^3 := Nat.le_self_pow (by decide : 3 ≠ 0) L
  have cap := a.tiny
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at cap
  have mul := Nat.mul_le_mul_right H.card le
  refine ⟨by omega,?_,by omega⟩
  rw [Nat.le_div_iff_mul_le (by omega : 0 < 100000*L),Nat.mul_comm,Nat.mul_assoc]
  omega

theorem Room.small (a : Room H L S M D m) (g : Sites T L H p) {X : ℕ} (x : X ≤ 2) :
    ∀ y ∈ H, 20 * slot X p y ≤ S := by
  intro y hy
  obtain ⟨lo,upper,_⟩ := g.range y hy
  have cmp : (p y).toNat ≤ 5*H.card*L^3 := by
    unfold stride at upper
    have le : p y ≤ ((5*H.card*L^3 : ℕ) : ℤ) := by push_cast; exact upper
    omega
  rw [Nat.mul_assoc,Nat.mul_comm H.card] at cmp
  have := a.threshold.2.2
  unfold slot
  omega

theorem path_open (a : Room H L S M D m) (g : PathSites T L m H p)
    (supply : S ≤ T.stock m) (long : 18*(extent L S+1+T.sites.card) ≤ T.lane.card) :
    ∃ P q A z J, Opening T H P p q L 2 S M (error D S H) A z ∧ Central T P q M ∧
      Guard T H P J S A ∧ J.card ≤ 18*(extent L S+1) ∧
      J ⊆ T.lane \ fence T ∧ P ⊆ H ∪ J ∪ T.leaf ∧ P.card ≤ H.card + J.card + S ∧
      2*(P ∩ T.leaf).card ≤ T.leaf.card := by
  obtain ⟨C,c,leaves,size,half⟩ := path_stock g
  have who : T.suppliers m ⊆ H :=
    (filter_subset _ _).trans (T.parents_sites.trans g.lower)
  obtain ⟨u,f,r,s⟩ := sale c g.toSites who (supply.trans size.symm.le) a.big a.even
    (.inr rfl : 2 = 0 ∨ 2 = 2) a.threshold.1 a.grow a.slow (a.small g.toSites le_rfl)
    a.threshold.2.1
  obtain ⟨w,z⟩ := fragments (by decide : 2 ≤ 18) long
  have v : Host T H C p L S D u f r w := ⟨s,g.upper,leaves,z⟩
  obtain ⟨P,q,A,b,J,open_,center,guard,count,sub,t,small⟩ := v.paths a.wide
  refine ⟨P,q,A,b,J,open_,center,guard,count,sub,t.trans
    (union_subset_union Subset.rfl leaves),small,?_⟩
  apply le_trans _ half
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨px,lx⟩ := mem_inter.mp hx
  apply (mem_union.mp (t px)).resolve_left
  intro m
  have yes : x ∈ T.core := by
    rcases mem_union.mp m with h|h
    · exact fence_core (g.upper h)
    exact (mem_sdiff.mp (mem_sdiff.mp (sub h)).1).1
  exact T.mem_core.mp yes (T.mem_leaf.mp lx)

theorem copy_open (a : Room H L S M D m)
    (g : LeafSites T B (C.image T.R.parent) (reserve T C) L K d H p)
    (root : T.R.root ∈ B) (ok : C ⊆ T.copies B)
    (many : S ≤ C.card)
    (enough : ∀ x ∈ C, m ≤ (T.down C (T.R.parent x)).card) :
    ∃ P q A z Y, Opening T H P p q L 0 S M (error D S H) A z ∧
      Y ⊆ C ∧ Chosen T H P Y S A := by
  have owners (x) (hx : x ∈ C) := (T.mem_roots.mp (T.mem_copies.mp (ok hx)).1).2.2
  have c := copy_stock g owners enough
  obtain ⟨kid,y⟩ := pairs root ok g.inside g.hubs
  obtain ⟨u,f,r,s⟩ := sale c g.toSites ((image_subset_iff.mpr owners).trans g.hubs)
    many a.big a.even (.inl rfl : 0 = 0 ∨ 0 = 2) a.threshold.1 a.grow a.slow
    (a.small g.toSites (by decide)) a.threshold.2.1
  exact s.copies_tight y a.wide

#print axioms path_open
#print axioms copy_open

end Cut.MixOpen
