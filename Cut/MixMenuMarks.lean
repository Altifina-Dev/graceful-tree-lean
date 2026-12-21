import Cut.MixMenuEvents

/-!
The menus produced by a scheme have bounded participation in both
directions. Every compatible set of marks has the desired product law.
-/

namespace Cut.MixMenu.Scheme

open Finset Pick
open scoped Classical
noncomputable section

variable {X R : Type*} [Fintype X] {b d : ℕ} (s : Scheme X R b d)

theorem limited (i : X ⊕ R) : (univ.filter fun a => i ∈ s.watch a).card ≤ d := by
  cases i with
  | inl a =>
    have e : (univ.filter fun c => Sum.inl a ∈ s.watch c) = {a} := by
      ext
      simp [eq_comm]
    rw [e,card_singleton]
    exact s.pos
  | inr r => simpa only [pub] using s.degree r

theorem local_win (a : X) : Uses (s.watch a) (s.win a) := by
  intro x y g
  exact forall_congr' fun i => forall_congr' fun hi =>
    by rw [g i hi]

variable [Fintype R]

theorem compatible (t : Finset X)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (s.ask i) (s.ask j)) :
    prob (menus s.laws) (fun x => ∀ a ∈ t, s.win a x) = ∏ a ∈ t, s.target a := by
  rw [prob_prod s.laws t s.watch s.win (fun i _ => s.local_win i)
    (fun i hi j hj ne => s.disjoint ne (h _ hi _ hj ne))]
  exact prod_congr rfl fun a _ => s.chance a

theorem alternatives (t : Finset X)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬ Disjoint (s.ask i) (s.ask j)) :
    prob (menus s.laws) (fun x => ∃ a ∈ t, s.win a x) = ∑ a ∈ t, s.target a := by
  rw [prob_sum (menus s.laws) t s.win]
  · exact sum_congr rfl fun a _ => s.chance a
  intro x _ i hi j hj p q
  exact Classical.byContradiction fun ne => h _ hi _ hj ne (s.exclusive p q ne)

#print axioms limited
#print axioms compatible
#print axioms alternatives

end
end Cut.MixMenu.Scheme
