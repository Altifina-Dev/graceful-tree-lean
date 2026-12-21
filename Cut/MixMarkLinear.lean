import Cut.MixMarkTotals

/-!
There is a positive linear number of expected pending windows.
Each positive label occurs in a complete batch, so even the
whole-batch offers alone give a lower bound.
-/

namespace Cut.MixMark.Library
open MixRepair MixMenu Finset
open scoped Classical
noncomputable section

variable {path : Bool} {M K : ℤ} {r : ℕ} (p : Library path M K r)
    (c : Rates (width r)) (z : MixWeight.Tuple path → ℝ)

theorem freq_nonneg (a : Asset) : 0 ≤ p.freq c a := (prob_bounds _ _).1

theorem batch_freq {a : Asset} (m : a ∈ p.available) : c.θ ≤ p.freq c a := by
  obtain ⟨i,_,h⟩ := mem_biUnion.mp m
  have g : (c.θ)^1 ≤ p.freq c a := by
    refine relabel (p.pool.store.book.batch c {i} (card_singleton i).le ?_) ?_
    · intro u hu v hv ne
      exact False.elim (ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))
    exact fun _ f => p.pool.store.book.taken_mark c (f i (mem_singleton_self _)) h
  rwa [pow_one] at g

theorem available_many : M.toNat ≤ p.available.card := by
  let s := (Icc 1 M).image Asset.label
  have sub : s ⊆ p.available := by
    intro a ha
    obtain ⟨j,h,rfl⟩ := mem_image.mp ha
    obtain ⟨u,v⟩ := mem_Icc.mp h
    have allow : (Asset.label j).Allowed path M := by
      cases path <;> simp [Asset.Allowed] <;> omega
    obtain ⟨i,m⟩ := p.single_offer allow trivial
    exact mem_biUnion.mpr ⟨_,mem_univ _,m⟩
  have inj : Function.Injective Asset.label := fun _ _ e => Asset.label.inj e
  have m := card_le_card sub
  rw [show s = (Icc 1 M).image Asset.label from rfl,card_image_of_injective _ inj,Int.card_Icc] at m
  omega

theorem linear_total :
    c.θ * M.toNat ≤ 6*(p.measure c z).total := by
  have lo : c.θ*(M.toNat:ℝ) ≤ (MixClose.width path:ℝ)*(p.measure c z).total := by
    rw [← p.total_freq]
    refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr p.available_many)
      (c.pos.le.trans c.order)) ?_
    simpa [mul_comm] using sum_le_sum (fun a ha => p.batch_freq c (a := a) ha)
  have non : 0 ≤ (p.measure c z).total := by
    rw [← p.head_freq]
    exact sum_nonneg fun a _ => p.freq_nonneg c a
  exact lo.trans (mul_le_mul_of_nonneg_right
    (by cases path <;> norm_num [MixClose.width,arity,steps]) non)

#print axioms linear_total

end
end Cut.MixMark.Library
