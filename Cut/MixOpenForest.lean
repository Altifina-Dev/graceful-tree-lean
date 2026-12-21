import Cut.MixOpenTrackGuard

/-!
Physical forest opening, including all free tips and their offers.
The scan chooses the exact opening length, at most three times
the length of the left row.
-/

namespace Cut.MixOpen
open G57 MixSupply Slice Finset
open scoped Classical

variable {T : Tree} {H U F : Finset T.V} {p q : T.V → ℤ}
    {L G D t y N : ℕ} {z w a b : ℕ → T.V} {E : Finset Scan.Pair} {r : ℕ → ℕ}

theorem Scan.State.placed {B : Finset ℕ} (s : Scan.State L G B (L*t) y E r)
    (large : 1024 ≤ L) :
    (forestP T H p (L*t) E r a b).card ≤ H.card + 2*(L*t+y) := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_image_le.trans (card_union_le _ _))
    (card_image_le.trans (card_union_le _ _))).trans
  have cmp : (H.image (slot (L*t) p)).card ≤ H.card := card_image_le
  have : (Scan.entries (L*t) r).card ≤ L*t := card_image_le.trans (card_range _).le
  have : (Scan.targets E).card ≤ E.card := card_image_le
  have := s.limits large
  have := s.ahead
  rw [card_range]
  omega

theorem forest_open (root : T.R.root ∈ H) (h : Sites T L H p)
    (routes : T.Routes U (10000*G) L D F) (large : 1024 ≤ L) (gap : 1 ≤ G)
    (many : t+H.card ≤ F.card) (tiny : 100*L^3*H.card ≤ L*t)
    (room : 21*(L*t) < N) :
    ∃ S P q A f J, 2*(L*t) ≤ S ∧ S ≤ 3*(L*t) ∧ Set.EqOn q p H ∧
      Frame T H P q (L*t) S (N-S) ∧ Sparse T P q (N-S) G H.card ∧
      Menu T P q (N-S) S L A f ∧ Guard T H P J S A ∧
      J.card ≤ 3*(L*t)*(D+1)^2 ∧ Closed T.R J ∧ (∀ x ∈ J, T.Clear H D 2 x) ∧
      P ⊆ H ∪ J ∧ P.card ≤ H.card + 2*S := by
  obtain ⟨z,c⟩ := tracks root routes large gap many
  obtain ⟨y,E,r,s⟩ := Scan.run c.supply
  obtain ⟨w,e⟩ := c.twigs
  obtain ⟨a,b,v⟩ := c.rows s h w
  have limits := s.limits large
  have ahead := s.ahead
  let S := L*t+y
  have sizes : 2*(L*t) ≤ S ∧ S ≤ 3*(L*t) := by unfold S; omega
  have wide : 6*S < N-S := by omega
  have small (x) (hx : x ∈ H) : 20*p x ≤ (↑(L*t) : ℤ) := by
    have le : 20 * (5 * (H.card : ℤ) * stride L) ≤ (↑(L*t) : ℤ) := by
      unfold stride
      replace tiny : ((100*L^3*H.card : ℕ) : ℤ) ≤ ↑(L*t) := by exact_mod_cast tiny
      push_cast at *
      exact le_trans (by apply le_of_eq; ring) tiny
    exact (Int.mul_le_mul_of_nonneg_left (h.range x hx).2.1 (by decide : (0:ℤ) ≤ 20)).trans le
  have bound : ∀ i ∈ H.image (slot (L*t) p), i ≤ 2*(L*t+y) := by
    intro i hi
    obtain ⟨x,m,rfl⟩ := mem_image.mp hi
    have := small x m
    unfold slot
    omega
  have diagram := s.diagram c.supply (by simp) bound
  have seat := v.seating c s h e
  obtain ⟨q,coord,eq⟩ := seat.coords S (N-S)
  obtain ⟨f,menu⟩ := v.menu c s e coord diagram small wide
  obtain ⟨sub,guard⟩ := v.guard c s e
  exact ⟨S,_,q,_,f,_,sizes.1,sizes.2,eq,coord.frame seat diagram wide h.lengths eq,
    s.sparse gap coord diagram seat wide,menu,guard,c.fringe_size,c.closed,c.protected_layers,
    sub,s.placed large⟩

#print axioms forest_open

end Cut.MixOpen
