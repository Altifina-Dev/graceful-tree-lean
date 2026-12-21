import Cut.MixMenuBook

namespace Cut.MixMenu
open Finset Pick
open scoped Classical
noncomputable section

def degree (n : ℕ) := n*(n+1)+1

structure Rates (n : ℕ) where
  θ : ℝ
  ψ : ℝ
  pos : 0 < ψ
  order : ψ ≤ θ
  small : θ*(degree n : ℝ)^n ≤ 1

theorem rekey {I A : Type*} [Fintype I] {p : I → Law A} {f : (I → A) → Prop}
    {d e : DecidableEq I} {x : ℝ} (h : prob (@menus I A d p _) f = x) :
    prob (@menus I A e p _) f = x := by rw [Subsingleton.elim e d]; exact h

namespace Book

variable {X Y R : Type*} {n : ℕ} [DecidableEq R] (p : Book X Y R n)

def price (c : Rates n) (a : p.Atom) := if a.2.isSome then c.ψ else c.θ

theorem prices (c : Rates n) (a : p.Atom) :
    c.ψ ≤ p.price c a ∧ p.price c a ≤ c.θ := by
  unfold price
  split <;> simp [c.order]

variable [Fintype X]

def draw (c : Rates n) : Scheme p.Atom R n (degree n) where
  ask := p.asks
  target := p.price c
  pos := Nat.succ_pos _
  width a := (card_le_card (p.asks_sub a)).trans (p.sparse.size _)
  degree r := by
    obtain ⟨s,h,g⟩ := p.scope.cover r
    apply le_trans _ (h.trans (Nat.le_succ _))
    apply card_le_card
    intro a ha
    exact g a (by simpa using ha)
  lo a := c.pos.le.trans (p.prices c a).1
  hi a := (mul_le_mul_of_nonneg_right (p.prices c a).2 (by positivity)).trans c.small

abbrev Coord (c : Rates n) := (p.draw c).Coord
abbrev State (c : Rates n) := p.Coord c → Option p.Atom
def laws (c : Rates n) := (p.draw c).finite.laws
def win (c : Rates n) := (p.draw c).finite.win
def marked (c : Rates n) (y : Y) (x : p.State c) := ∃ a, y ∈ p.issue a ∧ p.win c a x

theorem coord_size (c : Rates n) :
    Fintype.card (p.Coord c) ≤ Fintype.card X*(n+1)*(1+n) :=
  (p.draw c).total.trans (Nat.mul_le_mul_right _ p.size)

theorem no_overlap (c : Rates n) {a b : p.Atom} {x : p.State c}
    (h : p.win c a x) (g : p.win c b x) (d : a ≠ b) : Disjoint (p.asks a) (p.asks b) :=
  (p.draw c).same.mp ((p.draw c).finite.exclusive h g d)

theorem chance (c : Rates n) (t : Finset p.Atom)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (p.asks i) (p.asks j)) :
    prob (menus (p.laws c)) (fun x => ∀ a ∈ t, p.win c a x) =
      ∏ a ∈ t, p.price c a :=
  rekey ((p.draw c).finite.compatible t fun i hi j hj ne => (p.draw c).same.mpr (h i hi j hj ne))

#print axioms coord_size
#print axioms no_overlap
#print axioms chance

end Book
end
end Cut.MixMenu
