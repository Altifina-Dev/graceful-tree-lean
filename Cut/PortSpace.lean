import Cut.Fibers
import Cut.Offer
import Mathlib.Data.Int.Interval

/-!
For a fixed signed translate, one residue in the trial interval has at
most one point for each quotient. Counting these quotients leaves enough
simultaneous choices even after removal of all locally damaged entries.
-/

namespace Cut.Fibers
open Finset Rotation Rotation.Fresh

private def trials (K : ℤ) := Icc (-(K/10)) (K/10)

variable {s : ℕ} {K p a u : ℤ}

private theorem quotient_count (a : ℤ) (hp : 10000000 ≤ p) (hk : 10^10 ≤ K) :
    (Icc ((a-K/10)/p) ((a+K/10)/p)).card ≤ K.toNat / 20000000 := by
  let l := (a-K/10)/p
  let h := (a+K/10)/p
  have pos : 0 < p := by omega
  have lo : a-K/10 < (l+1)*p :=
    (Int.ediv_lt_iff_lt_mul pos).mp (show l < l+1 by omega)
  have hi : h*p ≤ a+K/10 :=
    (Int.le_ediv_iff_mul_le pos).mp (le_refl h)
  change (Icc l h).card ≤ _
  rw [Int.card_Icc]
  by_cases e : l+1 ≤ h
  · have gap := Int.mul_le_mul_of_nonneg_left hp (show 0 ≤ h-(l+1) by omega)
    rw [sub_mul h (l+1) p] at gap
    omega
  · omega

private theorem residue_count (a r : ℤ) (sign : u = 1 ∨ u = -1)
    (hp : 10000000 ≤ p) (hk : 10^10 ≤ K) :
    ((trials K).filter (fun t => (a+u*t) % p = r)).card ≤ K.toNat / 20000000 := by
  have pos : 0 < p := by omega
  refine le_trans (card_le_card_of_injOn (fun t => (a+u*t)/p) ?_ ?_) (quotient_count a hp hk)
  · intro t ht
    have h := mem_Icc.mp (mem_filter.mp ht).1
    exact mem_Icc.mpr ⟨Int.ediv_le_ediv pos (by rcases sign with rfl | rfl <;> omega),
      Int.ediv_le_ediv pos (by rcases sign with rfl | rfl <;> omega)⟩
  · intro t ht v hv eq
    have e := (mem_filter.mp ht).2.trans (mem_filter.mp hv).2.symm
    change (a+u*t)/p = (a+u*v)/p at eq
    have h := Int.mul_ediv_add_emod (a+u*t) p
    have k := Int.mul_ediv_add_emod (a+u*v) p
    rw [eq,e] at h
    rcases sign with rfl | rfl <;> omega

private theorem banned_count (a : ℤ) (S : Finset ℤ) (small : S.card ≤ 40000)
    (sign : u = 1 ∨ u = -1) (hp : 10000000 ≤ p) (hk : 10^10 ≤ K) :
    ((trials K).filter (fun t => (a+u*t) % p ∈ S)).card ≤ K.toNat / 500 := by
  let bad (r : ℤ) := (trials K).filter fun t => (a+u*t) % p = r
  have cap := card_biUnion_le_card_mul S bad (K.toNat / 20000000)
    (fun r _ => residue_count a r sign hp hk)
  refine (card_le_card ?_).trans (cap.trans ((Nat.mul_le_mul_right _ small).trans (by omega)))
  intro t ht
  obtain ⟨hv, hs⟩ := mem_filter.mp ht
  exact mem_biUnion.mpr ⟨_,hs,mem_filter.mpr ⟨hv,rfl⟩⟩

private theorem damage_count (a : ℤ) (S : Finset ℤ) (small : (S.card : ℤ) ≤ K/10000)
    (sign : u = 1 ∨ u = -1) :
    ((trials K).filter (fun t => a+u*t ∈ S)).card ≤ K.toNat / 10000 := by
  refine le_trans (card_le_card_of_injOn (fun t => a+u*t) (t := S) ?_ ?_) (by omega)
  · exact fun _ ht => (mem_filter.mp ht).2
  · intro t _ v _ e
    change a+u*t = a+u*v at e
    rcases sign with rfl | rfl <;> omega

/-- All 24 tests can simultaneously avoid both lists of forbidden residues
and the exceptional values in their individual columns. -/
theorem port_space (A B : Finset ℤ) (damaged : Edge → Finset ℤ)
    (ha : A.card ≤ 40000) (hb : B.card ≤ 40000)
    (hd : ∀ e, ((damaged e).card : ℤ) ≤ K/10000)
    (hk : 10^10 ≤ K) (hs : 100000*(s : ℤ) ≤ K) (es : List Edge) :
    Rich s K es (fun e x => Within (6*K) x ∧ x % P ∉ A ∧ x % Q ∉ B ∧ x ∉ damaged e) := by
  intro C hc tests
  let bad (b : Test) :=
    ((trials K).filter fun t => (b.2.1+b.2.2*t) % P ∈ A) ∪
    ((trials K).filter fun t => (b.2.1+b.2.2*t) % Q ∈ B) ∪
    ((trials K).filter fun t => b.2.1+b.2.2*t ∈ damaged b.1)
  have bound (b : Test) (h : b ∈ C) : (bad b).card ≤ K.toNat / 200 := by
    have sign := (tests b h).2.1
    have i := banned_count b.2.1 A ha sign (p := P) (by decide) hk
    have j := banned_count b.2.1 B hb sign (p := Q) (by decide) hk
    have k := damage_count b.2.1 (damaged b.1) (hd b.1) sign
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (card_union_le _ _) k).trans
    exact (Nat.add_le_add (Nat.add_le_add i j) le_rfl).trans (by omega)
  refine ⟨trials K \ C.biUnion bad, ?_, ?_⟩
  · have cap := (card_biUnion_le_card_mul C bad _ bound).trans (Nat.mul_le_mul_right _ hc)
    have size : (trials K).card = (K/10 + 1 - -(K/10)).toNat := Int.card_Icc _ _
    exact lt_of_lt_of_le (by omega) (le_card_sdiff (C.biUnion bad) (trials K))
  · intro t ht
    obtain ⟨ht,free⟩ := mem_sdiff.mp ht
    have h : Within (K/10) t := mem_Icc.mp ht
    refine ⟨h, ?_⟩
    intro b hb'
    have ok : t ∉ bad b := fun he => free (mem_biUnion.mpr ⟨b,hb',he⟩)
    exact ⟨(tests _ hb').2.2 _ h,
      fun e => ok (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,e⟩))),
      fun e => ok (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht,e⟩))),
      fun e => ok (mem_union_right _ (mem_filter.mpr ⟨ht,e⟩))⟩

#print axioms port_space

end Cut.Fibers
