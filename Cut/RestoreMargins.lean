import Cut.RestoreLoans

/-!
The margins contain arbitrary residual depths. Reverse the ordered ranks
in each short interval and residue. Even two ranks at one depth cost a
bounded number of donor leaves.
-/

namespace Cut.Restore
open Finset

variable {p : Profile} {D : Finset ℤ} {I Z S μ : ℤ} {q : ℕ}

private theorem reverse_ranks (R : Finset ℤ) :
    ∃ σ : ℤ → ℤ, Set.BijOn σ ↑R ↑R ∧
      ∀ i ∈ R, ∀ j ∈ R, i < j → σ j < σ i := by
  let e := R.orderIsoOfFin rfl
  let σ (i : ℤ) := if hi : i ∈ R then (e (e.symm ⟨i, hi⟩).rev).val else i
  have eq (k : Fin R.card) : σ (e k).val = (e k.rev).val := by
    unfold σ
    rw [dif_pos (e k).property]
    change (e (e.symm (e k)).rev).val = _
    rw [e.symm_apply_apply]
  have repr (i : ℤ) (hi : i ∈ R) : ∃ k, (e k).val = i :=
    ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hm (i : ℤ) (hi : i ∈ R) : σ i ∈ R ∧ σ (σ i) = i := by
    obtain ⟨k, rfl⟩ := repr i hi
    rw [eq, eq, Fin.rev_rev]
    exact ⟨(e k.rev).property, rfl⟩
  refine ⟨σ, ⟨fun i hi => (hm i hi).1, ?_, fun i hi => ⟨_, hm i hi⟩⟩, ?_⟩
  · intro i hi j hj h
    exact (hm i hi).2.symm.trans ((congrArg σ h).trans (hm j hj).2)
  · intro i hi j hj h
    obtain ⟨a, rfl⟩ := repr i hi
    obtain ⟨b, rfl⟩ := repr j hj
    rw [eq, eq]
    exact e.strictMono (Fin.rev_lt_rev.mpr (e.lt_iff_lt.mp h))

private theorem reverse_charge {R : Finset ℤ} {σ : ℤ → ℤ}
    (anti : ∀ i ∈ R, ∀ j ∈ R, i < j → σ j < σ i) (l : ℕ) :
    (R.filter fun i => gap i (σ i) = l).card ≤ 4 := by
  let code (i : ℤ) := (i % 2, decide (depth i ≤ depth (σ i)))
  have cap : ((Icc (0 : ℤ) 1) ×ˢ (univ : Finset Bool)).card = 4 := by
    rw [card_product, Int.card_Icc, card_univ, Fintype.card_bool]
    decide
  rw [← cap]
  apply card_le_card_of_injOn code
  · intro i _
    exact mem_product.mpr ⟨mem_Icc.mpr (by unfold code; dsimp; omega), mem_univ _⟩
  · intro i hi j hj e
    obtain ⟨hi, h₁⟩ := mem_filter.mp hi
    obtain ⟨hj, h₂⟩ := mem_filter.mp hj
    simp only [code, Prod.mk.injEq, decide_eq_decide] at e
    unfold gap depth at h₁ h₂
    unfold depth at e
    rcases lt_trichotomy i j with h | h | h
    · have := anti i hi j hj h
      omega
    · exact h
    · have := anti j hj i hi h
      omega

theorem short_interval (p : Profile)
    (close : ∀ i ∈ D, ∀ j ∈ D, (i - j) % 4 = 0 ∧ ((i - j).natAbs : ℤ) ≤ 4 * μ) :
    Plan p D (donorFee μ 4) := by
  obtain ⟨σ, bij, anti⟩ := reverse_ranks (ranks p D)
  have hc (i : ℤ) (hi : i ∈ ranks p D) :=
    close _ (mem_ranks.mp hi).1 _ (mem_ranks.mp (bij.mapsTo hi)).1
  refine ⟨σ, bij, fun i hi => (hc i hi).1, ?_⟩
  intro l
  unfold donorFee
  split
  · exact reverse_charge anti l
  next h =>
    have eq : ((ranks p D).filter fun i => gap i (σ i) = l) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hi, e⟩ := mem_filter.mp hi
      exact h (e ▸ (hc i hi).2)
    rw [eq, card_empty]

private lemma close_quotient {x y w : ℤ} (pos : 0 < w) (h : x / w = y / w) :
    ((x - y).natAbs : ℤ) ≤ w := by
  have hx := Int.mul_ediv_add_emod x w
  rw [h] at hx
  have hy := Int.mul_ediv_add_emod y w
  have := Int.emod_lt_of_pos x pos
  have := Int.emod_lt_of_pos y pos
  have := Int.emod_nonneg x pos.ne'
  have := Int.emod_nonneg y pos.ne'
  omega

/-- At most `q` intervals on each of the four residues at either end. -/
theorem margins (p : Profile) (wide : 0 < μ) (cap : 2 * S ≤ q * (4 * μ))
    (bounds : D ⊆ Icc I (Z + S)) (outside : ∀ j ∈ D, j ∉ interior I Z S) :
    Plan p D (donorFee μ (32 * q)) := by
  let pos (j : ℤ) := if j < I + 2 * S then j - I else Z + S - j
  let tag (j : ℤ) := (decide (j < I + 2 * S), j % 4, pos j / (4 * μ))
  let K := (univ : Finset Bool) ×ˢ Icc (0 : ℤ) 3 ×ˢ Ico (0 : ℤ) (q : ℤ)
  let F (z : Bool × ℤ × ℤ) := D.filter fun j => tag j = z
  have hk (j : ℤ) (hj : j ∈ D) : tag j ∈ K := by
    obtain ⟨lo, hi⟩ := mem_Icc.mp (bounds hj)
    have h := outside j hj
    rw [interior, mem_Icc] at h
    have window : 0 ≤ pos j ∧ pos j < 2 * S := by unfold pos; split <;> omega
    refine mem_product.mpr ⟨mem_univ _, mem_product.mpr
      ⟨mem_Icc.mpr (by simp only [tag]; omega), mem_Ico.mpr ?_⟩⟩
    change 0 ≤ pos j / (4 * μ) ∧ pos j / (4 * μ) < (q : ℤ)
    exact ⟨Int.ediv_nonneg window.1 (by omega),
      (Int.ediv_lt_iff_lt_mul (by omega : 0 < 4 * μ)).mpr (window.2.trans_le cap)⟩
  have dis : K.toSet.PairwiseDisjoint F := by
    intro x _ y _ h
    exact disjoint_left.mpr fun _ hi hj =>
      h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have eq : D = K.biUnion F := by
    ext j
    constructor
    · exact fun h => mem_biUnion.mpr ⟨tag j, hk j h, mem_filter.mpr ⟨h, rfl⟩⟩
    · intro h
      obtain ⟨x, _, hx⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hx).1
  have each (z : Bool × ℤ × ℤ) (_ : z ∈ K) : Plan p (F z) (donorFee μ 4) := by
    apply short_interval
    intro i hi j hj
    have e : tag i = tag j := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    simp only [tag, Prod.mk.injEq, decide_eq_decide] at e
    have close := close_quotient (by omega : 0 < 4 * μ) e.2.2
    unfold pos at close
    split_ifs at close <;> omega
  rw [eq]
  apply (Plan.combine K F (fun _ => donorFee μ 4) dis each).mono
  intro l
  have hc : K.card = 2 * (4 * q) := by simp [K, Int.card_Ico]
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, hc]
  unfold donorFee
  split <;> omega

/-- The full plan leaves nothing unused through depth `Z+S`. -/
theorem restored_plan {a e : ℤ} {d x : ℤ → ℤ} (H : Columns I Z S a e d)
    (L : Loans I Z μ (holes I Z S d) x)
    (clear : ∀ j ∈ protectedDepths I Z S d x, p j = true)
    (wide : 0 < μ) (cap : 2 * S ≤ q * (4 * μ)) :
    Plan p (Icc I (Z + S)) (fun l => donorFee μ (32 * q + 4) l + groups I Z d l) := by
  let A := holes I Z S d ∪ covered I Z d
  let J := Icc I (Z + S)
  have sub : A ⊆ J := by
    intro j hj
    rcases mem_union.mp hj with h | h
    · have b := mem_Icc.mp (mem_sdiff.mp h).1
      have := H.positive
      have := H.spread
      have := H.span
      exact mem_Icc.mpr (by omega)
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
      exact H.fits hv
  have outside : ∀ j ∈ J \ A, j ∉ interior I Z S := by
    intro j hj hi
    have hn := (mem_sdiff.mp hj).2
    exact hn (mem_union_left _ (mem_sdiff.mpr ⟨hi, fun h => hn (mem_union_right _ h)⟩))
  have edge := margins p wide cap (show J \ A ⊆ J from sdiff_subset) outside
  have bulk : Plan p A _ := Loans.cover_plan H L clear
  have both := edge.union bulk sdiff_disjoint
  rw [sdiff_union_of_subset sub] at both
  apply both.mono
  intro l
  unfold donorFee
  split <;> omega

#print axioms restored_plan

end Cut.Restore
