import Cut.MixOpenLeadCount

/-!
Numerical data for either supplier opening. The owner of a right
depth y is the parent of the scheduled vertex numbered y−2X.
All site labels in this interface are local.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

def slot (X : ℕ) {V : Type*} (p : V → ℤ) (x : V) := X+(p x).toNat

noncomputable def lhs (L X S : ℕ) (u f : ℕ → ℕ) {V : Type*} (H : Finset V) (p : V → ℤ) :=
  H.image (slot X p) ∪ extras L X S u f

structure Market (T : Tree) (H C : Finset T.V) (p : T.V → ℤ)
    (L X S D : ℕ) (u f : ℕ → ℕ) (r : ℕ → T.V) : Prop where
  scale : Scale L X S D u
  sites : Sites T L H p
  small : ∀ x ∈ H, 20*slot X p x ≤ S
  few : H.card ≤ S/(100000*L)
  stock : S ≤ C.card
  order : Order C (fun v => p (T.R.parent v)) r
  owners : ∀ x ∈ C, T.R.parent x ∈ H
  cost : ∀ i < S, (u i : ℤ) = p (T.R.parent (r i))
  repairs : Choices L X S (gaps X S u) f

variable {T : Tree} {H C A : Finset T.V} {p : T.V → ℤ}
    {L X S D m : ℕ} {u f : ℕ → ℕ} {r : ℕ → T.V}

theorem sale (a : Stock T A C L m p) (h : Sites T L H p) (sub : A ⊆ H)
    (stock : S ≤ C.card) (big : 1024 ≤ L) (even : 2 ∣ L)
    (init : X = 0 ∨ X = 2) (room : 100000*L ≤ S) (slow : 100000*L ≤ D)
    (large : 60*D*L^3 ≤ m) (small : ∀ x ∈ H, 20*slot X p x ≤ S)
    (few : H.card ≤ S/(100000*L)) :
    ∃ u f r, Market T H C p L X S D u f r := by
  obtain ⟨r,u,ord,start,e⟩ := a.start large (by omega : X ≤ 2) stock
  have owners : ∀ x ∈ C, T.R.parent x ∈ H := fun x hx => sub (a.group x hx)
  have s : Scale L X S D u := by
    refine ⟨start,big,even,by omega,slow,room,?_⟩
    intro i hi
    have m := owners _ (ord.mem (hi.trans_le stock))
    have z := (h.range _ m).2.2
    have step : 8 ∣ L^3 := pow_dvd_pow_of_dvd even 3
    have g : (8 : ℤ) ∣ (u i : ℤ) := by
      rw [e i hi]
      exact dvd_trans (show (8 : ℤ) ∣ stride L by unfold stride; exact_mod_cast step) z
    exact_mod_cast g
  obtain ⟨f,w⟩ := s.fill
  exact ⟨u,f,r,s,h,small,few,stock,ord,owners,e,w⟩

theorem Market.scheduled (s : Market T H C p L X S D u f r) {y : ℕ}
    (hy : y ∈ depths X S) : r (y-2*X) ∈ C ∧
      slot X p (T.R.parent (r (y-2*X))) = supply X u y := by
  have low : y-2*X < S := by have := (mem_Ico.mp hy).2; omega
  refine ⟨s.order.mem (low.trans_le s.stock),?_⟩
  rw [slot,← s.cost _ low,Int.toNat_natCast]
  rfl

theorem Market.line (s : Market T H C p L X S D u f r) {y : ℕ}
    (hy : y ∈ ordinary L X S) : supply X u y ∈ H.image (slot X p) := by
  obtain ⟨a,b⟩ := s.scheduled (mem_sdiff.mp hy).1
  exact mem_image.mpr ⟨_,s.owners _ a,b⟩

theorem Market.slot_inj (s : Market T H C p L X S D u f r) :
    Set.InjOn (slot X p) H := by
  intro x hx y hy e
  have := (s.sites.range _ hx).1
  have := (s.sites.range _ hy).1
  apply s.sites.labels hx hy
  unfold slot at e
  omega

theorem Market.slot_grid (s : Market T H C p L X S D u f r) {i : ℕ}
    (h : i ∈ H.image (slot X p)) : X ≤ i ∧ L^3 ∣ i-X ∧ 2 ∣ i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨lo,_,grid⟩ := s.sites.range _ hx
  have z : L^3 ∣ (p x).toNat := by
    have e : stride L ∣ ((p x).toNat : ℤ) := by rw [Int.toNat_of_nonneg lo]; exact grid
    unfold stride at e
    exact_mod_cast e
  have small : 2 ∣ (p x).toNat := dvd_trans (dvd_pow s.scale.even (by decide : 3 ≠ 0)) z
  have := s.scale.origin
  rw [slot,Nat.add_sub_cancel_left]
  exact ⟨by omega,z,by omega⟩

#print axioms sale
#print axioms Market.slot_grid

end Cut.MixOpen
