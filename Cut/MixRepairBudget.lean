import Cut.MixRepairPrepare

/-!
One budget covers every use of a designated row and bounds the
size of the last list of terminals. The depth depends only on
the ratio of the two scales.
-/

namespace Cut.MixRepair
open Rotation Rotation.Fresh List

def OddFresh (path : Bool) (M : ℤ) (pool : List Port) (n : ℕ) :=
  path = true → ∀ e ∈ lengths path, ∀ banned : List Port, banned.length ≤ n →
    ∃ r, Trial M r ∧ r%2 ≠ gap M%2 ∧ Signed M e r ∈ pool ∧ Signed M e r ∉ banned

def budget (d r : ℕ) :=
  5*r + signCost (25*r) + cost d * (25*r + 6*signCost (25*r))

def packetAssets (path : Bool) (M K : ℤ) (intact : List Port) :=
  inventory path ((packets path K intact).map (realize path M))

structure Supply (path : Bool) (M K : ℤ) (owner : Port → Pot) (pool intact : List Port)
    (n : ℕ) : Prop where
  rows : Ordinary path K (Good path M) owner pool
  start : FirstChoices path M pool n
  odd : OddFresh path M pool n
  pairs : Pairs path M pool n
  contract : Choices path K (Good path M) pool n
  central : Rich (6*n+3) K (edges path) (fun e x => (e,x) ∈ intact)

variable {path : Bool} {M K : ℤ} {owner : Port → Pot} {pool ts left : List Port}
  {n d r k : ℕ}

theorem OddFresh.after (h : OddFresh path M pool n) (p : pool.Perm (ts ++ left))
    (size : ts.length ≤ n) : OddChoice path M left := by
  intro b e he
  obtain ⟨r,a,t,hp,out⟩ := h b e he ts size
  exact ⟨r,a,t,(mem_append.mp (p.subset hp)).resolve_left out⟩

theorem signCost_mono (h : k ≤ r) : signCost k ≤ signCost r := by
  unfold signCost
  omega

theorem budget_mono (h : k ≤ r) (d : ℕ) : budget d k ≤ budget d r := by
  have p := signCost_mono (show 25*k ≤ 25*r by omega)
  unfold budget
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))

theorem budget_spend (size : budget d r ≤ n) (a : k ≤ 25*r) :
    5*r + signCost k + cost d * (k + 6*signCost k) ≤ n := by
  have p := signCost_mono a
  exact le_trans (Nat.add_le_add (Nat.add_le_add_left p _) (Nat.mul_le_mul_left _ (by omega)))
    size

theorem Good.depth (h : 10 ≤ K) (ratio : 25*M ≤ (d:ℤ)*K) {z : Port} (g : Good path M z) :
    Reach K d z.2 := by
  have := g.2.1
  have := abs_nonneg z.2
  unfold Reach
  omega

theorem ordinary_join {us vs : List Port} {xs ys : List Asset} (split : pool.Perm (us ++ vs))
    (a : (xs ++ ordinaryAssets path M owner us).Perm ys) :
    (xs ++ ordinaryAssets path M owner pool).Perm (ys ++ ordinaryAssets path M owner vs) := by
  refine ((ordinary_split split path M owner).append_left xs).trans ?_
  rw [← append_assoc]
  exact a.append_right _

#print axioms budget_spend

end Cut.MixRepair
