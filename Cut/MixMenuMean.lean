import Cut.MixMenuRates

/-!
The common weight of one batch is the sum of its probability
as a whole and the probability of one of its individual offers.
-/

namespace Cut.MixMenu.Book
open Finset Pick
open scoped Classical
noncomputable section

variable {X Y R : Type*} {n : ℕ} [DecidableEq R] (p : Book X Y R n)

theorem intersect {a b : p.Atom} {y : Y} (h : y ∈ p.issue a) (g : y ∈ p.issue b) :
    ¬ Disjoint (p.asks a) (p.asks b) := by
  obtain ⟨r,hr⟩ := p.need y
  exact fun e => disjoint_left.mp e (mem_biUnion.mpr ⟨y,h,hr⟩)
    (mem_biUnion.mpr ⟨y,g,hr⟩)

theorem one_sum (c : Rates n) (i : X) (f : Y → ℝ) :
    ∑ a : Option ↥(p.goods i),
      p.price c ⟨i,a⟩ * ∑ y ∈ p.issue ⟨i,a⟩, f y =
    (c.θ+c.ψ) * ∑ y ∈ p.goods i, f y := by
  rw [Fintype.sum_option,add_mul]
  simp only [price,issue,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,
    if_false,if_true,sum_singleton,← mul_sum,sum_coe_sort]

variable [Fintype X]

theorem mean (c : Rates n) (f : Y → ℝ) :
    (∑ a : p.Atom, p.price c a * ∑ y ∈ p.issue a, f y) =
      (c.θ+c.ψ) * ∑ i : X, ∑ y ∈ p.goods i, f y := by
  rw [Fintype.sum_sigma,mul_sum]
  exact sum_congr rfl fun i _ => p.one_sum c i f

theorem mark_prob (c : Rates n) (y : Y) :
    prob (menus (p.laws c)) (p.marked c y) =
      (c.θ+c.ψ) * ∑ i : X, hit (y ∈ p.goods i) := by
  let t := back p.issue y
  have eq : p.marked c y = fun x => ∃ a ∈ t, p.win c a x := by
    funext x
    simp [marked,t]
  have no (i) (hi : i ∈ t) (j) (hj : j ∈ t) (_ : i ≠ j) :
      ¬ Disjoint ((p.draw c).finite.ask i) ((p.draw c).finite.ask j) :=
    fun d => p.intersect (mem_back.mp hi) (mem_back.mp hj) ((p.draw c).same.mp d)
  rw [eq]
  refine (rekey ((p.draw c).finite.alternatives t no)).trans ?_
  change ∑ a ∈ back p.issue y, p.price c a = _
  have actual (s : Finset Y) : (∑ z ∈ s, hit (y = z)) = hit (y ∈ s) := by
    simp [hit]
  have e := p.mean c (fun z => hit (y = z))
  simp_rw [actual] at e
  rw [← e,back,sum_filter]
  exact sum_congr rfl fun a _ => by by_cases h : y ∈ p.issue a <;> simp [h]

#print axioms mean
#print axioms mark_prob

end
end Cut.MixMenu.Book
