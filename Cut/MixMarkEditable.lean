import Cut.MixMarkBurden
import Cut.MixMarkStock

/-!
For any positive rate for entire batches, a sufficiently small
individual rate leaves a positive fraction available for edits.
This implication uses the same audit for every later target.
-/

namespace Cut.MixMark.Library
open MixRepair MixMenu Finset
open scoped Classical
noncomputable section

variable {path : Bool} {M K : ℤ} {r : ℕ} (p : Library path M K r)
    (c : Rates (width r))

variable {x : p.State c} {ε : ℝ} {b : ℕ}

theorem guaranteed (thin : Limited c)
    (meas : Tracks (Pick.menus (p.menu c)) (p.audit c) ε x)
    (size : 1 ≤ fraction r c.θ*M.toNat)
    (err : ε ≤ fraction r c.θ*M.toNat)
    (edit : (b:ℝ) ≤ fraction r c.θ*M.toNat) :
    ∃ owner pool active extras n, Stock path M K owner pool active extras
      (p.pool.store.marked c x) n ∧ budget (25*r) (extras.length+73*b)+b ≤ n := by
  let e := (p.pool.store.bonus c x).card
  have up : (e:ℝ) ≤ 2*(fraction r c.θ*M.toNat) := by
    have a := (abs_sub_le_iff.mp (meas (p.countExtra c) (mem_insert_self _ _))).1
    have h := mul_le_mul_of_nonneg_right thin (Nat.cast_nonneg (α := ℝ) M.toNat)
    unfold e
    exact (p.extra_bound c x).trans (by linarith [p.extra_mean c])
  have ok := enough p.scale.enough c err size (bill_le size up edit)
  obtain ⟨owner,st,_⟩ := p.certify_stock c meas ok.1 ok.2
  refine ⟨owner,_,_,_,_,st,?_⟩
  rw [length_toList]
  exact le_rfl

theorem edit (thin : Limited c)
    (meas : Tracks (Pick.menus (p.menu c)) (p.audit c) ε x)
    (size : 1 ≤ fraction r c.θ*M.toNat)
    (err : ε ≤ fraction r c.θ*M.toNat)
    {target : Finset Asset}
    (small : (((p.pool.store.marked c x \ target).card +
      (target \ p.pool.store.marked c x).card : ℕ):ℝ) ≤ fraction r c.θ*M.toNat)
    (legal : Legal path M target.toList) (law : Law path target.toList) :
    ∃ out, (inventory path out).Perm target.toList ∧ ∀ u ∈ out, u.Valid path M := by
  obtain ⟨_,_,_,_,_,st,budget⟩ := p.guaranteed c thin meas size err small
  have hk := p.scale.size
  have hm := p.scale.small
  have m : M ≤ (r:ℤ)*K := by
    have b := Int.ofNat_le.mpr p.scale.enough
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ M),Nat.cast_mul,
      Int.toNat_of_nonneg (by omega : 0 ≤ K)] at b
    exact b
  refine st.edit hk (by omega) ?_ le_rfl budget legal law
  push_cast
  linarith

#print axioms guaranteed
#print axioms edit

end
end Cut.MixMark.Library
