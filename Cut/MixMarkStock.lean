import Cut.MixMarkAudit

/-!
The audit certifies the edit stock with simple inequalities on
its size. The upper error on additional entries is charged only
once. Both kinds of repair tests use a lower error.
-/

namespace Cut.MixMark.Library
open MixRepair MixMenu Finset
open scoped Classical
noncomputable section

variable {path : Bool} {M K : ℤ} {r : ℕ} (p : Library path M K r)
    (c : Rates (width r))

variable {n : ℕ} {x : p.State c} {ε : ℝ}

theorem certify_stock
    (meas : Tracks (Pick.menus (p.menu c)) (p.audit c) ε x)
    (ord : 2000*((n:ℝ)+ε) < c.θ^6 * K.toNat)
    (pkt : 10*(↑(1008*(6*n+3) : ℕ)+ε) < c.θ^24 * K.toNat) :
    ∃ owner, Stock path M K owner (p.whole c x) (p.active c x)
      (p.pool.store.bonus c x).toList (p.pool.store.marked c x) n ∧
      ((p.pool.store.bonus c x).card:ℝ) ≤
        c.ψ*(1000*(M.toNat : ℝ)*(width r + (1:ℝ)))+ε := by
  obtain ⟨owner,rows,parts⟩ := p.decompose c x
  have hk := p.scale.size
  have θ0 := c.pos.le.trans c.order
  refine ⟨owner,⟨rows,parts,?_,Central.rich ?_ (by omega)⟩,?_⟩
  · intro q hq
    have e := (abs_sub_le_iff.mp (meas (p.inspect c q)
      (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hq))))).2
    have low := p.ordinary_test c hq
    have size : (K.toNat:ℝ) ≤ 2000*(tests path M K q).card := by
      exact_mod_cast tests_count hk hq
    have up := mul_le_mul_of_nonneg_left size (pow_nonneg θ0 6)
    have h : (n:ℝ) < p.inspect c q x := by unfold inspect at *; linarith
    rw [inspect,tally_eq] at h
    exact Nat.cast_lt.mp h
  · intro C hC
    have e := (abs_sub_le_iff.mp (meas (p.certify c C)
      (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hC))))).2
    have low := p.packet_test c hC
    have size : (K.toNat:ℝ) ≤ 10*(slotSet K).card := by
      exact_mod_cast (slotSet_size (K := K) (by omega)).1
    have up := mul_le_mul_of_nonneg_left size (pow_nonneg θ0 24)
    have h : (↑(1008*(6*n+3) : ℕ):ℝ) < p.certify c C x := by unfold certify at *; linarith
    rw [certify,tally_eq] at h
    exact Nat.cast_lt.mp h
  have e := (abs_sub_le_iff.mp (meas (p.countExtra c) (mem_insert_self _ _))).1
  exact (p.extra_bound c x).trans (by linarith [p.extra_mean c])

#print axioms certify_stock

end
end Cut.MixMark.Library
