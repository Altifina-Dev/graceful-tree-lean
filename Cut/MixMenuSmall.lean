import Cut.MixMenuRates

/-!
Prescribing one asset inspects only its possible suppliers.
Different prescribed entries that need the same resource cannot
be obtained from different successful offers.
-/

namespace Cut.MixMenu.Book
open Finset Pick
open scoped Classical
noncomputable section

variable {X Y R : Type*} {n : ℕ} [DecidableEq R] (p : Book X Y R n)

theorem included : Bounded n p.goods := by
  refine ⟨p.count,?_⟩
  intro y
  obtain ⟨r,hr⟩ := p.need y
  obtain ⟨s,h,g⟩ := p.sparse.cover r
  exact ⟨s,h,fun x hy => g _ (mem_biUnion.mpr ⟨_,hy,hr⟩)⟩

theorem single_use : Bounded (degree n) p.issue := by
  constructor
  · intro a
    have m := (card_le_card (p.subset a)).trans (p.count _)
    exact m.trans ((Nat.le_mul_of_pos_right _ (show 0 < n+1 by omega)).trans (Nat.le_succ _))
  intro y
  obtain ⟨r,hr⟩ := p.need y
  obtain ⟨s,h,g⟩ := p.scope.cover r
  exact ⟨s,h.trans (Nat.le_succ _),fun a hy => g _ (mem_biUnion.mpr ⟨_,hy,hr⟩)⟩

variable [Fintype X]

def tests (c : Rates n) (y : Y) :=
  (back p.issue y).biUnion (p.draw c).finite.watch

theorem limited (c : Rates n) :
    Bounded (degree n * (n+1+degree n)) (p.tests c) :=
  p.single_use.rev.compose (p.draw c).finite.bounded

theorem local_mark (c : Rates n) (y : Y) :
    Uses (p.tests c y) (p.marked c y) := by
  have e : p.marked c y = fun x => ∃ a ∈ back p.issue y, p.win c a x := by
    funext x
    simp [marked]
  rw [e]
  exact Uses.some (fun a _ => (p.draw c).finite.local_win a)

theorem thin (c : Rates n) (y : Y) :
    (c.θ+c.ψ) * ∑ i : X, hit (y ∈ p.goods i) ≤ (c.θ+c.ψ) * n := by
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (c.pos.le.trans c.order) c.pos.le)
  have size := p.included.rev.size y
  have e : ∑ i : X, hit (y ∈ p.goods i) = ((back p.goods y).card : ℝ) := by
    calc
      _ = ∑ _ ∈ back p.goods y, (1 : ℝ) := by
        rw [back,sum_filter]
        exact sum_congr rfl fun x _ => by by_cases h : y ∈ p.goods x <;> simp [h]
      _ = _ := by simp
  exact e.trans_le (Nat.cast_le.mpr size)

#print axioms limited
#print axioms thin

end
end Cut.MixMenu.Book
