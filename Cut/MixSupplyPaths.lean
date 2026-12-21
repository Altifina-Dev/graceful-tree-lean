import Cut.MixSupplyPathSites

/-!
Request half the leaves at each sufficiently large supplier. The
threshold grows slowly and the total lost at smaller suppliers
remains negligible.
-/

namespace Cut.MixSupply
open G57 Piles Finset Filter
open scoped Classical

namespace Tree
variable (T : Tree)

noncomputable def quota (k : ℕ) (x : T.V) :=
  if 2*k ≤ (pile T.G x).card then (pile T.G x).card / 2 else 0

noncomputable def suppliers (k : ℕ) := T.parents.filter (fun x => 2*k ≤ (pile T.G x).card)

noncomputable def stock (k : ℕ) := ∑ x ∈ T.suppliers k, T.quota k x

theorem quota_bound (k : ℕ) {x : T.V} (hx : x ∈ T.suppliers k) :
    k ≤ T.quota k x ∧ 2*T.quota k x ≤ (pile T.G x).card := by
  have := (mem_filter.mp hx).2
  rw [quota,if_pos this]
  omega

theorem leaf_total : ∑ x ∈ T.parents, (pile T.G x).card = T.leaf.card := by
  have eq (x : T.V) : pile T.G x = T.down T.leaf x := by
    ext y
    rw [T.leaf_pile,T.mem_down]
  simp only [eq]
  exact T.down_total (fun _ hx => mem_image_of_mem _ hx)

theorem stock_bound (k : ℕ) :
    T.leaf.card ≤ (2*k+1)*T.parents.card + 2*T.stock k := by
  have eq : T.stock k = ∑ x ∈ T.parents, T.quota k x := by
    unfold stock suppliers
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro x _
    unfold quota
    split <;> rfl
  rw [← T.leaf_total,eq,mul_sum,card_eq_sum_ones T.parents,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  unfold quota
  split <;> omega

end Tree

structure Paths (T : Family) : Prop where
  few : Tiny (orders T) (fun i => (T i).parents.card)
  sites : Tiny (orders T) (fun i => (T i).sites.card)
  contacts : Tiny (orders T) (fun i => (T i).contacts.card)
  supply : ∃ k : ℕ → ℕ, Grows k ∧
    ∀ᶠ i in U, (T i).leaf.card ≤ 3*(T i).stock (k i)

theorem paths {T : Family} (a : Mixed T)
    (tiny : Tiny (orders T) (fun i => (T i).parents.card)) : Paths T := by
  have sites : Tiny (orders T) (fun i => (T i).sites.card) :=
    (((tiny.add (a.grows.const 1)).mul 2)).mono
      (Eventually.of_forall (fun i => (T i).sites_bound))
  refine ⟨tiny,sites,(sites.mul 2).mono
    (Eventually.of_forall fun i => (T i).contacts_bound),?_⟩
  obtain ⟨k,g,small⟩ := tiny.slow
  have loss : Tiny (orders T) (fun i => (2*k i+1)*(T i).parents.card) := by
    apply ((small.mul 2).add tiny).mono
    exact Eventually.of_forall fun _ => by simp [Nat.add_mul,Nat.mul_assoc]
  refine ⟨k,g,?_⟩
  obtain ⟨d,h⟩ := a.leaves
  refine (h.and (loss (d*3))).mono ?_
  intro i hi
  have low : 3*((2*k i+1)*(T i).parents.card) < (T i).leaf.card := by
    by_contra! e
    have le := Nat.mul_le_mul_left d e
    rw [← Nat.mul_assoc] at le
    exact hi.2.not_ge (hi.1.trans le)
  have := (T i).stock_bound (k i)
  omega

#print axioms paths

end Cut.MixSupply
