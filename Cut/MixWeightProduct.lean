import Cut.MixWeightAccuracy
import Cut.PickMenuProduct

/-! Marginals of a product of finite laws. A pair observable
need not be a product of two single-coordinate observables. -/

noncomputable section
namespace Cut.MixWeight
open Finset
open scoped Classical

variable {I A : Type*}

theorem avg_exchange (p : Pick.Law I) (q : Pick.Law A) (f : I → A → ℝ) :
    p.avg (fun x => q.avg (f x)) = q.avg (fun y => p.avg (fun x => f x y)) := by
  simp only [Pick.Law.avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

section Menus
variable [Fintype I] [DecidableEq I] (p : I → Pick.Law A)

theorem read_one (i : I) (f : A → ℝ) :
    Pick.Depends p {i} (fun x => f (x i)) :=
  fun _ _ _ _ e => congrArg f (e i (mem_singleton_self _))

theorem read_pair {i j : I} (h : i ≠ j) (f : A → A → ℝ) :
    (Pick.menus p).avg (fun x => f (x i) (x j)) =
      (p i).avg (fun a => (p j).avg (f a)) := by
  let δ (a b : A) : ℝ := if b = a then 1 else 0
  have e (x : I → A) (hx : x ∈ (Pick.menus p).supp) :
      f (x i) (x j) = ∑ a ∈ (p i).supp, δ a (x i) * f a (x j) := by
    have m := (Pick.mem_menus p).mp hx i
    simp [δ,ite_mul,m]
  rw [(Pick.menus p).avg_congr e,Pick.Law.avg_sum]
  apply sum_congr rfl
  intro a ha
  have hit : (p i).avg (δ a) = (p i).mass a := by
    simp [Pick.Law.avg,δ,mul_ite,ha]
  rw [Pick.menus_mul p (read_one p i (δ a)) (read_one p j (f a)) (by simp [Ne.symm h]),
    Pick.menus_single,Pick.menus_single,hit]

theorem read_set {J : Type*} (s : Finset J) (idx : J → I) (inj : Set.InjOn idx s)
    (f : J → A → ℝ) :
    (Pick.menus p).avg (fun x => ∏ j ∈ s, f j (x (idx j))) =
      ∏ j ∈ s, (p (idx j)).avg (f j) := by
  have d : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → Disjoint ({idx j} : Finset I) {idx k} := by
    intro j hj k hk e
    simp [show idx k ≠ idx j from fun h => e (inj hj hk h.symm)]
  rw [Pick.menus_prod p s (fun j => {idx j}) (fun j x => f j (x (idx j)))
    (fun j _ => read_one p (idx j) (f j)) d]
  exact prod_congr rfl fun j _ => Pick.menus_single p (idx j) (f j)

end Menus

#print axioms read_pair
#print axioms read_set

end Cut.MixWeight
