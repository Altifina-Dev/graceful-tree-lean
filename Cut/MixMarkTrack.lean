import Cut.MixMarkLists
import Cut.MixMarkLinear
import Cut.MixCloseSpend

/-!
The greedy step uses the initial intervals of leaf anchors and
the two total counts. Include all of them in one family of tests.
-/

namespace Cut.MixMark.Library
open MixRepair MixMenu Finset MixClose
open scoped Classical
noncomputable section

variable {path : Bool} {M K : ℤ} {r : ℕ} (p : Library path M K r)
    (c : Rates (MixMark.width r)) (z : MixWeight.Tuple path → ℝ)

def prefixMean (path : Bool) (D : MixWeight.Reserve path) (j : ℕ) :=
  D.rows (fun u => hit (path = false ∧ u.a < j))

theorem prefix_freq (j : ℕ) :
    (∑ a ∈ p.available.filter (lowHead path j), p.freq c a) =
      prefixMean path (p.measure c z) j := by
  rw [p.sum_freq,prefixMean]
  apply MixWeight.Reserve.rows_congr
  intro u _
  cases path <;> simp [Row.assets,lowHead]

def monitors := insert p.available (insert (heads p.available)
  ((range (M.toNat+1)).image (fun j => p.available.filter (lowHead path j))))

theorem monitors_size : (p.readCounts c p.monitors).card ≤ M.toNat+3 := by
  refine card_image_le.trans ((card_insert_le _ _).trans ?_)
  refine (Nat.add_le_add_right ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le 1)) 1).trans ?_
  rw [card_range]

variable {ε : ℝ} {x : p.State c}

theorem monitored (h : Tracks (Pick.menus (p.menu c)) (p.readCounts c p.monitors) ε x) :
    let s := p.pool.store.marked c x
    let D := p.measure c z
    |(s.card:ℝ) - (MixClose.width path:ℝ)*D.total| ≤ ε ∧
    |((heads s).card:ℝ) - D.total| ≤ ε ∧
    ∀ j ≤ M.toNat, |((s.filter (lowHead path j)).card:ℝ) - prefixMean path D j| ≤ ε := by
  dsimp only
  have sub : p.pool.store.marked c x ⊆ p.available := filter_subset _ _
  have eq (f : Asset → Prop) [DecidablePred f] :
      (p.available.filter f ∩ p.pool.store.marked c x) = (p.pool.store.marked c x).filter f := by
    ext a
    simp only [mem_inter,mem_filter]
    exact ⟨fun e => ⟨e.2,e.1.2⟩,fun e => ⟨⟨sub e.1,e.2⟩,e.1⟩⟩
  have cnt := p.counts_pass c h
  refine ⟨?_,?_,?_⟩
  · have a := cnt _ (mem_insert_self _ _)
    rw [inter_eq_right.mpr sub] at a
    rw [← p.total_freq]
    exact a
  · have a := cnt _ (mem_insert_of_mem (mem_insert_self _ _))
    rw [← p.head_freq]
    unfold heads at a ⊢
    rw [eq] at a
    exact a
  intro j hj
  have a := cnt _ (mem_insert_of_mem (mem_insert_of_mem
    (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hj)))))
  rw [eq] at a
  rw [← p.prefix_freq]
  exact a

#print axioms monitored

end
end Cut.MixMark.Library
