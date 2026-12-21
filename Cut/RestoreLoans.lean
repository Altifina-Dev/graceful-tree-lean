import Cut.RestorePlan

/-! The protected exchanges. Divide the bases into borrowed and ordinary triples. -/

namespace Cut.Restore
open Finset Plan

def donorFee (μ : ℤ) (n l : ℕ) := if (l : ℤ) ≤ 4 * μ then n else 0
def groups (I Z : ℤ) (d : ℤ → ℤ) (l : ℕ) :=
  ∑ b ∈ bases I Z, groupFee (d b) l

variable {I Z S a E μ : ℤ} {d x : ℤ → ℤ} {p : Profile}

namespace Loans

def borrowed (d x : ℤ → ℤ) (y : ℤ) := insert y (triple d (x y))
def gapFee (x : ℤ → ℤ) (y : ℤ) (l : ℕ) := if l = (x y - y).natAbs then 4 else 0

variable (H : Columns I Z S a E d) (L : Loans I Z μ (holes I Z S d) x)

private theorem subset (hb : b ∈ bases I Z) : triple d b ⊆ covered I Z d := by
  rw [covered_eq]
  exact fun _ h => mem_biUnion.mpr ⟨b, hb, h⟩

private theorem not_triple {y b : ℤ} (hy : y ∈ holes I Z S d) (hb : b ∈ bases I Z) :
    y ∉ triple d b := fun h => (mem_sdiff.mp hy).2 (subset hb h)

include H L in
private theorem four (clear : ∀ j ∈ protectedDepths I Z S d x, p j = true)
    (y : ℤ) (hy : y ∈ holes I Z S d) :
    Plan p (borrowed d x y) (fun l => gapFee x y l + groupFee (d (x y)) l) := by
  let b := x y
  let z := d b
  have full : ∀ j ∈ borrowed d x y, p j = true :=
    fun j hj => clear j (mem_biUnion.mpr ⟨y, hy, hj⟩)
  have hc := L.chosen y hy
  have hz : 0 < z := H.positive.trans_le (H.limits _ hc.1).1
  have eq : borrowed d x y = ({b, y} : Finset ℤ) ∪ {b + 4 * z, b + 8 * z} := by
    ext j
    simp only [borrowed, triple, b, z, mem_insert, mem_singleton, mem_union]
    tauto
  rw [eq] at full ⊢
  have left := Plan.swap (x := b) (y := y) (full b (by simp)) (full y (by simp)) hc.2.2.2
  have right := Plan.swap (x := b + 4 * z) (y := b + 8 * z)
    (full _ (by simp)) (full _ (by simp)) (by omega)
  have hdis : Disjoint ({b, y} : Finset ℤ) {b + 4 * z, b + 8 * z} := by
    have low : y < b := hc.2.1
    apply disjoint_left.mpr
    intro i hi hj
    simp only [mem_insert, mem_singleton] at hi hj
    omega
  apply (left.union right hdis).mono
  intro l
  apply Nat.add_le_add (le_refl _)
  change _ ≤ groupFee z l
  unfold groupFee
  split_ifs <;> omega

include H L in
private theorem borrowed_disjoint :
    (holes I Z S d).toSet.PairwiseDisjoint (borrowed d x) := by
  intro y hy z hz ne
  have by' := (L.chosen y hy).1
  have bz := (L.chosen z hz).1
  have sep := H.disjoint by' bz (fun e => ne (L.fresh hy hz e))
  apply disjoint_left.mpr
  intro t ht ht'
  rcases mem_insert.mp ht with e | e <;> rcases mem_insert.mp ht' with f | f
  · exact ne (e.symm.trans f)
  · exact not_triple hy bz (e ▸ f)
  · exact not_triple hz by' (f ▸ e)
  · exact disjoint_left.mp sep e f

include L in
private theorem gap_charge (l : ℕ) :
    ∑ y ∈ holes I Z S d, gapFee x y l ≤ donorFee μ 4 l := by
  by_cases used : ∃ y ∈ holes I Z S d, l = (x y - y).natAbs
  · obtain ⟨y, hy, h⟩ := used
    have hc := L.chosen y hy
    rw [sum_eq_single_of_mem y hy]
    · unfold gapFee donorFee
      rw [if_pos h, if_pos (by omega)]
    · intro z hz ne
      have hc' := L.chosen z hz
      apply if_neg
      intro eq
      apply ne
      apply L.distances hz hy
      change x z - z = x y - y
      omega
  · have zero : ∑ y ∈ holes I Z S d, gapFee x y l = 0 :=
      sum_eq_zero fun y hy => if_neg fun eq => used ⟨y, hy, eq⟩
    rw [zero]
    exact Nat.zero_le _

include H L in
theorem cover_plan (clear : ∀ j ∈ protectedDepths I Z S d x, p j = true) :
    Plan p (holes I Z S d ∪ covered I Z d)
      (fun l => donorFee μ 4 l + groups I Z d l) := by
  let Y := holes I Z S d
  let U := bases I Z \ Y.image x
  have sub : Y.image x ⊆ bases I Z := by
    intro b hb
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    exact (L.chosen y hy).1
  have one := Plan.combine Y (borrowed d x)
    (fun y l => gapFee x y l + groupFee (d (x y)) l)
    (borrowed_disjoint H L) (four H L clear)
  have two : Plan p (U.biUnion (triple d)) (fun l => ∑ b ∈ U, groupFee (d b) l) := by
    apply Plan.combine U (triple d) (fun b => groupFee (d b))
    · exact fun _ hb _ hc hne =>
        H.disjoint (mem_sdiff.mp hb).1 (mem_sdiff.mp hc).1 hne
    · exact fun b hb => three p d b (H.positive.trans_le (H.limits b (mem_sdiff.mp hb).1).1)
  have dis : Disjoint (Y.biUnion (borrowed d x)) (U.biUnion (triple d)) := by
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨y, hy, ht⟩ := mem_biUnion.mp hj
    obtain ⟨b, hb, hv⟩ := mem_biUnion.mp hj'
    obtain ⟨hb, ne⟩ := mem_sdiff.mp hb
    rcases mem_insert.mp ht with e | e
    · exact not_triple hy hb (e ▸ hv)
    · have hne : x y ≠ b := fun f => ne (mem_image.mpr ⟨_, hy, f⟩)
      exact disjoint_left.mp (H.disjoint (L.chosen y hy).1 hb hne) e hv
  have eq : holes I Z S d ∪ covered I Z d =
      Y.biUnion (borrowed d x) ∪ U.biUnion (triple d) := by
    ext j
    rw [mem_union, mem_union]
    constructor
    · rintro (hj | hj)
      · exact Or.inl (mem_biUnion.mpr ⟨j, hj, mem_insert_self _ _⟩)
      · rw [covered_eq] at hj
        obtain ⟨b, hb, ht⟩ := mem_biUnion.mp hj
        by_cases h : b ∈ Y.image x
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
          exact Or.inl (mem_biUnion.mpr ⟨y, hy, mem_insert_of_mem ht⟩)
        · exact Or.inr (mem_biUnion.mpr ⟨b, mem_sdiff.mpr ⟨hb, h⟩, ht⟩)
    · rintro (hj | hj)
      · obtain ⟨y, hy, ht⟩ := mem_biUnion.mp hj
        rcases mem_insert.mp ht with e | h
        · exact Or.inl (e.symm ▸ hy)
        · exact Or.inr (subset (L.chosen y hy).1 h)
      · obtain ⟨b, hb, ht⟩ := mem_biUnion.mp hj
        exact Or.inr (subset (mem_sdiff.mp hb).1 ht)
  rw [eq]
  apply (one.union two dis).mono
  intro l
  have reindex : ∑ b ∈ Y.image x, groupFee (d b) l = ∑ y ∈ Y, groupFee (d (x y)) l :=
    sum_image L.fresh
  rw [sum_add_distrib, Nat.add_assoc, ← reindex]
  unfold U groups
  conv_lhs =>
    rhs
    rw [Nat.add_comm, sum_sdiff sub]
  exact Nat.add_le_add_right (gap_charge L l) _

end Loans

#print axioms Loans.cover_plan

end Cut.Restore
