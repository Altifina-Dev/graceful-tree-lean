import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Section 11. We keep depths in the original units. Sorting the parameters
once across the four residues gives an injection of the three columns.
Compare with constant spacing and discard the last eight times the spread
from the comparison interval. Every remaining point maps into the interior.
-/

namespace Cut.Restore
open Finset

def bases (I Z : ℤ) := (Icc I Z).filter fun b => b % 12 < 4
def interior (I Z S : ℤ) := Icc (I + 2 * S) (Z - S)
def domain (I Z : ℤ) := bases I Z ×ˢ Icc (0 : ℤ) 2
def lift (d : ℤ → ℤ) (v : ℤ × ℤ) := v.1 + 4 * v.2 * d v.1
def covered (I Z : ℤ) (d : ℤ → ℤ) := (domain I Z).image (lift d)
def holes (I Z S : ℤ) (d : ℤ → ℤ) := interior I Z S \ covered I Z d

/-- The allocated spacings lie between `a` and `a + E` and increase weakly. -/
structure Columns (I Z S a E : ℤ) (d : ℤ → ℤ) : Prop where
  positive : 0 < a
  spread : 0 ≤ E
  span : 8 * (a + E) < S
  residue : a % 3 = 1
  limits : ∀ b ∈ bases I Z, a ≤ d b ∧ d b ≤ a + E ∧ d b % 3 = 1
  sorted : ∀ b ∈ bases I Z, ∀ b' ∈ bases I Z, b ≤ b' → d b ≤ d b'

variable {I Z S a E : ℤ} {d : ℤ → ℤ} {v w : ℤ × ℤ} {j b : ℤ}

theorem mem_base : b ∈ bases I Z ↔ I ≤ b ∧ b ≤ Z ∧ b % 12 < 4 := by
  simp [bases, and_assoc]

theorem mem_domain : v ∈ domain I Z ↔ v.1 ∈ bases I Z ∧ 0 ≤ v.2 ∧ v.2 ≤ 2 := by
  simp [domain]

namespace Columns

variable (H : Columns I Z S a E d)

include H

private lemma residue_lift (hv : v ∈ domain I Z) :
    lift d v % 12 = v.1 % 12 + 4 * v.2 := by
  obtain ⟨hb, hk, hk'⟩ := mem_domain.mp hv
  have hb' := mem_base.mp hb
  have h := H.limits v.1 hb
  have : v.2 = 0 ∨ v.2 = 1 ∨ v.2 = 2 := by omega
  unfold lift
  rcases this with e | e | e <;> rw [e] <;> omega

theorem injective : Set.InjOn (lift d) ↑(domain I Z) := by
  intro v hv w hw he
  have rv := H.residue_lift hv
  have rw' := H.residue_lift hw
  rw [he] at rv
  obtain ⟨bv, hv₀, hv₂⟩ := mem_domain.mp hv
  obtain ⟨bw, hw₀, hw₂⟩ := mem_domain.mp hw
  have h₁ := mem_base.mp bv
  have h₂ := mem_base.mp bw
  have same : v.2 = w.2 := by omega
  apply Prod.ext _ same
  have h : v.2 = 0 ∨ v.2 = 1 ∨ v.2 = 2 := by omega
  unfold lift at he
  rw [← same] at he
  by_cases e : v.1 ≤ w.1
  · have := H.sorted _ bv _ bw e
    rcases h with hk | hk | hk <;> rw [hk] at he <;> omega
  · have := H.sorted _ bw _ bv (by omega)
    rcases h with hk | hk | hk <;> rw [hk] at he <;> omega

theorem fits (hv : v ∈ domain I Z) : lift d v ∈ Icc I (Z + S) := by
  obtain ⟨hb, hk, hk'⟩ := mem_domain.mp hv
  have h := H.limits _ hb
  have hb' := mem_base.mp hb
  have := H.positive
  have := H.span
  rw [mem_Icc]
  unfold lift
  have : v.2 = 0 ∨ v.2 = 1 ∨ v.2 = 2 := by omega
  rcases this with e | e | e <;> rw [e] <;> omega

private def ideal (a j : ℤ) := (j - 4 * (j % 12 / 4) * a, j % 12 / 4)

private lemma compare (hj : j ∈ interior I Z S) :
    ideal a j ∈ domain I Z ∧ lift (fun _ => a) (ideal a j) = j ∧
    j ≤ lift d (ideal a j) ∧ lift d (ideal a j) ≤ j + 8 * E := by
  obtain ⟨lo, hi⟩ := mem_Icc.mp hj
  have := H.span
  have := H.positive
  have := H.spread
  have := H.residue
  have hk : j % 12 / 4 = 0 ∨ j % 12 / 4 = 1 ∨ j % 12 / 4 = 2 := by omega
  have h : ideal a j ∈ domain I Z := by
    rw [mem_domain, mem_base]
    unfold ideal
    dsimp
    rcases hk with e | e | e <;> rw [e] <;> omega
  have lim := H.limits _ (mem_domain.mp h).1
  refine ⟨h, ?_⟩
  simp only [lift, ideal] at lim ⊢
  rcases hk with e | e | e <;> rw [e] at lim ⊢ <;> omega

/-- The bound is simultaneous over all four residues. -/
theorem holes_card : ((holes I Z S d).card : ℤ) ≤ 8 * E := by
  let J := Icc (I + 2 * S) (Z - S - 8 * E)
  have he := H.spread
  have hsub : J ⊆ interior I Z S := by
    intro x hx
    have := mem_Icc.mp hx
    exact mem_Icc.mpr (by omega)
  have bound : J.card ≤ (interior I Z S ∩ covered I Z d).card := by
    apply card_le_card_of_injOn (fun x => lift d (ideal a x))
    · intro x hx
      have g := H.compare (hsub hx)
      have := mem_Icc.mp hx
      exact mem_inter.mpr ⟨mem_Icc.mpr (by dsimp; omega), mem_image.mpr ⟨_, g.1, rfl⟩⟩
    · intro x hx y hy e
      have h := H.compare (hsub hx)
      have g := H.compare (hsub hy)
      exact h.2.1.symm.trans ((congrArg (lift (fun _ => a)) (H.injective h.1 g.1 e)).trans g.2.1)
  have hc := card_sdiff_add_card_inter (interior I Z S) (covered I Z d)
  unfold holes
  unfold J at bound
  rw [Int.card_Icc] at bound
  rw [interior, Int.card_Icc] at hc
  unfold interior at *
  omega

end Columns

theorem base_covered (d : ℤ → ℤ) (hb : b ∈ bases I Z) : b ∈ covered I Z d :=
  mem_image.mpr ⟨(b, 0), mem_domain.mpr ⟨hb, le_rfl, by dsimp; decide⟩, by simp [lift]⟩

/-- Simultaneous distinctness of the chosen bases and the donor offsets. -/
structure Loans (I Z μ : ℤ) (Y : Finset ℤ) (x : ℤ → ℤ) : Prop where
  chosen : ∀ y ∈ Y, x y ∈ bases I Z ∧ y < x y ∧ x y ≤ y + 4 * μ ∧ (x y - y) % 4 = 0
  fresh : Set.InjOn x ↑Y
  distances : Set.InjOn (fun y => x y - y) ↑Y

private lemma candidates {μ y : ℤ} (hy : y ∈ interior I Z S) (wide : 4 * μ ≤ S) (hs : 0 ≤ S) :
    ∃ B : Finset ℤ, (B.card : ℤ) = μ.toNat / 3 ∧
      ∀ x ∈ B, x ∈ bases I Z ∧ y < x ∧ x ≤ y + 4 * μ ∧ (x - y) % 4 = 0 := by
  let f (i : ℕ) : ℤ := y + 4 * (3 - y % 12 / 4 + 3 * i)
  have hf : Function.Injective f := by intro i j h; unfold f at h; omega
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hy
  refine ⟨(range (μ.toNat / 3)).image f, ?_, ?_⟩
  · rw [card_image_of_injective _ hf, card_range]
    omega
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range] at hi
    rw [mem_base]
    unfold f
    omega

private theorem choose_loans {μ : ℤ} {Y : Finset ℤ} (inside : Y ⊆ interior I Z S)
    (wide : 4 * μ ≤ S) (hs : 0 ≤ S) (small : 2 * (Y.card : ℤ) < μ / 3) :
    ∃ x, Loans I Z μ Y x := by
  induction Y using Finset.induction_on with
  | empty => exact ⟨id, by simp, by simp, by simp⟩
  | @insert y Y hy ih =>
    rw [card_insert_of_notMem hy] at small
    obtain ⟨x, hx⟩ := ih ((subset_insert y Y).trans inside) (by omega)
    obtain ⟨B, hB, spec⟩ := candidates (inside (mem_insert_self y Y)) wide hs
    let bad := Y.image x ∪ Y.image (fun z => x z - z + y)
    have hbad : bad.card < B.card := by
      have h := (card_union_le (Y.image x) (Y.image (fun z => x z - z + y))).trans
        (Nat.add_le_add card_image_le card_image_le)
      unfold bad
      omega
    obtain ⟨b, hb, fresh⟩ := exists_mem_notMem_of_card_lt_card hbad
    let g := Function.update x y b
    have gy : g y = b := Function.update_self ..
    have gz (z : ℤ) (hz : z ∈ Y) : g z = x z :=
      Function.update_of_ne (show z ≠ y from fun e => hy (e ▸ hz)) ..
    have fe (z : ℤ) (hz : z ∈ Y) : g z ≠ g y ∧ g z - z ≠ g y - y := by
      rw [gz z hz, gy]
      exact ⟨fun e => fresh (mem_union_left _ (mem_image.mpr ⟨z, hz, e⟩)),
        fun e => fresh (mem_union_right _ (mem_image.mpr ⟨z, hz, by omega⟩))⟩
    refine ⟨g, ?_, ?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · rw [gy]
        exact spec b hb
      · rw [gz z hz']
        exact hx.chosen z hz'
    · intro u hu v hv e
      rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
      · rfl
      · exact ((fe v hv').1 e.symm).elim
      · exact ((fe u hu').1 e).elim
      · rw [gz _ hu', gz _ hv'] at e
        exact hx.fresh hu' hv' e
    · intro u hu v hv e
      change g u - u = g v - v at e
      rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
      · rfl
      · exact ((fe v hv').2 e.symm).elim
      · exact ((fe u hu').2 e).elim
      · rw [gz _ hu', gz _ hv'] at e
        exact hx.distances hu' hv' e

def triple (d : ℤ → ℤ) (b : ℤ) : Finset ℤ := {b, b + 4 * d b, b + 8 * d b}

theorem mem_triple : j ∈ triple d b ↔ ∃ k : ℤ, (0 ≤ k ∧ k ≤ 2) ∧ lift d (b, k) = j := by
  constructor
  · simp only [triple, mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, by simp [lift]⟩
    · exact ⟨1, by decide, by simp [lift]⟩
    · exact ⟨2, by decide, by simp [lift]⟩
  · rintro ⟨k, hk, rfl⟩
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [triple, lift]

theorem covered_eq : covered I Z d = (bases I Z).biUnion (triple d) := by
  ext j
  constructor
  · intro hj
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
    have h := mem_domain.mp hv
    exact mem_biUnion.mpr ⟨v.1, h.1, mem_triple.mpr ⟨v.2, h.2, rfl⟩⟩
  · intro hj
    obtain ⟨b, hb, ht⟩ := mem_biUnion.mp hj
    obtain ⟨k, hk, e⟩ := mem_triple.mp ht
    exact mem_image.mpr ⟨(b, k), mem_domain.mpr ⟨hb, hk⟩, e⟩

theorem Columns.disjoint (H : Columns I Z S a E d) :
    (bases I Z).toSet.PairwiseDisjoint (triple d) := by
  intro b hb c hc ne
  apply disjoint_left.mpr
  intro j hj hj'
  obtain ⟨k, hk, he⟩ := mem_triple.mp hj
  obtain ⟨l, hl, hf⟩ := mem_triple.mp hj'
  exact ne (congrArg Prod.fst (H.injective ((mem_domain (v := (b, k))).mpr ⟨hb, hk⟩)
    ((mem_domain (v := (c, l))).mpr ⟨hc, hl⟩) (he.trans hf.symm)))

def protectedDepths (I Z S : ℤ) (d x : ℤ → ℤ) :=
  (holes I Z S d).biUnion fun y => insert y (triple d (x y))

/-- Select all loans and the forbidden set before the tree restoration. -/
theorem protect (H : Columns I Z S a E d) {μ : ℤ} (wide : 4 * μ ≤ S)
    (few : 16 * E < μ / 3) (budget : 32 * E ≤ I) :
    ∃ x, Loans I Z μ (holes I Z S d) x ∧ ((protectedDepths I Z S d x).card : ℤ) ≤ I := by
  have size := H.holes_card
  have hS : 0 ≤ S := by have := H.positive; have := H.spread; have := H.span; omega
  obtain ⟨x, hx⟩ := choose_loans (Y := holes I Z S d) (sdiff_subset) wide hS (by omega)
  refine ⟨x, hx, ?_⟩
  have small : (protectedDepths I Z S d x).card ≤ (holes I Z S d).card * 4 := by
    apply card_biUnion_le_card_mul
    intro y _
    unfold triple
    apply le_trans (card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (card_insert_le _ _)
    apply Nat.succ_le_succ
    apply le_trans (card_insert_le _ _)
    simp
  omega

/-- A capacity unit is a spacing and its copy number in that group. -/
abbrev UnitSlot := ℤ ×ₗ ℕ

theorem allocate (P : Finset UnitSlot) (pos : 0 < a) (spread : 0 ≤ E)
    (span : 8 * (a + E) < S) (res : a % 3 = 1)
    (bounds : ∀ u ∈ P, a ≤ (ofLex u).1 ∧ (ofLex u).1 ≤ a + E ∧ (ofLex u).1 % 3 = 1)
    (room : (bases I Z).card ≤ P.card) :
    ∃ f : ℤ → UnitSlot, Set.MapsTo f ↑(bases I Z) ↑P ∧ Set.InjOn f ↑(bases I Z) ∧
      Columns I Z S a E (fun b => (ofLex (f b)).1) := by
  let e := (bases I Z).orderIsoOfFin rfl
  let g := P.orderEmbOfCardLe room
  let f (b : ℤ) := if hb : b ∈ bases I Z then g (e.symm ⟨b, hb⟩) else toLex (0, 0)
  have val (b : ℤ) (hb : b ∈ bases I Z) : f b = g (e.symm ⟨b, hb⟩) := dif_pos hb
  have mem (b : ℤ) (hb : b ∈ bases I Z) : f b ∈ P := by
    rw [val b hb]
    exact orderEmbOfCardLe_mem ..
  refine ⟨f, fun b hb => mem b hb, ?_, pos, spread, span, res, fun b hb => bounds _ (mem b hb), ?_⟩
  · intro b hb c hc eq
    rw [val b hb, val c hc] at eq
    exact congrArg Subtype.val (e.symm.injective (g.injective eq))
  · intro b hb c hc le
    rw [val b hb, val c hc]
    exact Prod.Lex.monotone_fst _ _ (g.monotone (e.symm.monotone le))

#print axioms protect
#print axioms allocate

end Cut.Restore
