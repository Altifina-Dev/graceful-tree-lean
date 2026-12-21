import Cut.Hall
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
The opposite-parent pairs in Section 12.
The Boolean strip index is false for low, true for high.
The two leaves belonging to a pair have distinct indices even for equal offsets.
-/

namespace Cut.Hall
open Finset

variable {ι : Type*} {p D : ℕ} {d : ι → ℤ}

/-- An inner index is the only representative of its residue in the enlarged interval. -/
private lemma unique_lift {x y : ℤ} (hx : -(D : ℤ) ≤ x ∧ x ≤ (p : ℤ) + D)
    (hy : (D : ℤ) ≤ y ∧ y ≤ (p : ℤ) - D)
    (he : (x : ZMod (p + 1)) = (y : ZMod (p + 1))) : x = y := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

/-- At most one index away from the end bands can be unused. -/
private lemma one_hole [Fintype ι] (size : Fintype.card ι = p) (f : ι → ℤ)
    (fit : ∀ i, -(D : ℤ) ≤ f i ∧ f i ≤ (p : ℤ) + D)
    (distinct : Function.Injective fun i => (f i : ZMod (p + 1))) :
    Set.Subsingleton {j : ℤ | (D : ℤ) ≤ j ∧ j ≤ (p : ℤ) - D ∧ j ∉ Set.range f} := by
  classical
  let used := univ.image fun i => (f i : ZMod (p + 1))
  have card : used.card = p := (card_image_of_injective _ distinct).trans (card_univ.trans size)
  have missing (x : ℤ) (hx : (D : ℤ) ≤ x ∧ x ≤ (p : ℤ) - D ∧ x ∉ Set.range f) :
      (x : ZMod (p + 1)) ∉ used := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    exact hx.2.2 ⟨i, unique_lift (fit i) ⟨hx.1, hx.2.1⟩ hi⟩
  intro x hx y hy
  obtain ⟨hx₁, hx₂, hx₃⟩ := hx
  obtain ⟨hy₁, hy₂, hy₃⟩ := hy
  apply unique_lift (D := D) (p := p) (by omega) ⟨hy₁, hy₂⟩
  by_contra hne
  have hx' := missing x ⟨hx₁, hx₂, hx₃⟩
  have hy' := missing y ⟨hy₁, hy₂, hy₃⟩
  have hm : (x : ZMod (p + 1)) ∉ insert (y : ZMod (p + 1)) used := by
    rw [mem_insert]
    exact not_or.mpr ⟨hne, hx'⟩
  have h := (insert (x : ZMod (p + 1)) (insert (y : ZMod (p + 1)) used)).card_le_univ
  rw [card_insert_of_notMem hm, card_insert_of_notMem hy', card, ZMod.card] at h
  omega

/-- The two indices of each pair before translating the whole block. -/
structure Placement (d : ι → ℤ) (p D : ℕ) where
  pos : Bool → ι → ℤ
  low : ∀ i, 0 ≤ pos false i ∧ pos false i ≤ p
  high : ∀ i, pos true i = pos false i - d i
  fits : ∀ s i, -(D : ℤ) ≤ pos s i ∧ pos s i ≤ (p : ℤ) + D
  distinct : ∀ s, Function.Injective fun i => (pos s i : ZMod (p + 1))
  holes : ∀ s, Set.Subsingleton
    {j : ℤ | (D : ℤ) ≤ j ∧ j ≤ (p : ℤ) - D ∧ j ∉ Set.range (pos s)}

/-- Use Hall's arrows with displacements `-d`, lifting only their tails canonically. -/
theorem doubled_strips [Fintype ι] (size : Fintype.card ι = p)
    (bound : ∀ i, -(D : ℤ) ≤ d i ∧ d i ≤ D) : Nonempty (Placement d p D) := by
  obtain ⟨x, hxt, hxh⟩ := cyclic size (fun i => -(d i : ZMod (p + 1)))
  let f (s : Bool) (i : ι) := if s then (x i).val - d i else ((x i).val : ℤ)
  have low (i : ι) : 0 ≤ f false i ∧ f false i ≤ p := by
    have := (x i).val_lt
    change 0 ≤ ((x i).val : ℤ) ∧ ((x i).val : ℤ) ≤ p
    omega
  have fit (s : Bool) (i : ι) : -(D : ℤ) ≤ f s i ∧ f s i ≤ (p : ℤ) + D := by
    have h := low i
    have hb := bound i
    cases s
    · omega
    · change -(D : ℤ) ≤ f false i - d i ∧ f false i - d i ≤ (p : ℤ) + D
      omega
  have distinct (s : Bool) : Function.Injective fun i => (f s i : ZMod (p + 1)) := by
    cases s
    · simpa [f, ZMod.natCast_zmod_val] using hxt
    · simpa [f, ZMod.natCast_zmod_val, sub_eq_add_neg] using hxh
  exact ⟨f, low, fun _ => rfl, fit, distinct, fun s => one_hole size (f s) (fit s) (distinct s)⟩

namespace Placement

variable (b : Placement d p D)

/-- Input positions, indexed by strip and pair. -/
def input (l : Bool × ι) : Bool × ℤ := (l.1, b.pos l.1 l.2)

/-- If the opposite parents are low, the output strips exchange roles. -/
def turn (highParent : Bool) (z : Bool × ℤ) : Bool × ℤ :=
  (if highParent then z.1 else !z.1, z.2)

def output (highParent : Bool) (l : Bool × ι) : Bool × ℤ :=
  turn highParent (b.input (!l.1, l.2))

theorem input_injective : Function.Injective b.input := by
  rintro ⟨s, i⟩ ⟨t, j⟩ h
  obtain ⟨rfl, e⟩ := Prod.mk.inj h
  exact congrArg (Prod.mk s) (b.distinct s (congrArg (fun z : ℤ => (z : ZMod (p + 1))) e))

private lemma turn_injective (highParent : Bool) : Function.Injective (turn highParent) := by
  apply Function.LeftInverse.injective (g := turn highParent)
  rintro ⟨s, k⟩
  cases highParent <;> simp [turn]

theorem output_injective (highParent : Bool) : Function.Injective (b.output highParent) := by
  rintro ⟨s, i⟩ ⟨t, j⟩ h
  have e := b.input_injective (turn_injective highParent h)
  simpa using e

/-- The two lists have exactly the same holes on corresponding strips. -/
theorem same_holes (highParent : Bool) (z : Bool × ℤ) :
    turn highParent z ∈ Set.range (b.output highParent) ↔ z ∈ Set.range b.input := by
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨(!l.1, l.2), turn_injective highParent hl⟩
  · rintro ⟨⟨s, i⟩, rfl⟩
    exact ⟨(!s, i), by simp [output]⟩

theorem inner_holes (s : Bool) :
    Set.Subsingleton {j : ℤ | (D : ℤ) ≤ j ∧ j ≤ (p : ℤ) - D ∧
      (s, j) ∉ Set.range b.input} := by
  apply (b.holes s).anti
  rintro k ⟨h₁, h₂, h₃⟩
  exact ⟨h₁, h₂, fun ⟨i, hi⟩ => h₃ ⟨(s, i), congrArg (Prod.mk s) hi⟩⟩

/-- `base` is the actual depth at strip index zero, including any translation.
The low and high positions of an index are on opposite sides of the midpoint. -/
def coord (Q base : ℤ) (z : Bool × ℤ) : ℤ :=
  if z.1 then Q - (base + 4 * z.2) else base + 4 * z.2

def parent (a Q : ℤ) (highParent : Bool) (offset : ℤ) : ℤ :=
  a + (if highParent then Q else 0) + 4 * offset

def label (a Q base : ℤ) (l : Bool × ι) : ℤ :=
  a + coord Q base (b.input l)

def length (Q base : ℤ) (highParent : Bool) (l : Bool × ι) : ℤ :=
  coord Q base (b.output highParent l)

/-- This identity also accounts for the second block, with output strips exchanged. -/
theorem length_rule (Q base : ℤ) (highParent : Bool) (l : Bool × ι) :
    b.length Q base highParent l =
      if highParent then Q + 4 * d l.2 - coord Q base (b.input l)
      else coord Q base (b.input l) - 4 * d l.2 := by
  obtain ⟨s, i⟩ := l
  cases highParent <;> cases s <;>
    simp [length, output, turn, input, coord, b.high] <;> omega

variable {Q base : ℤ}

private theorem coord_inj (upper : 2 * (base + 4 * ((p : ℤ) + D)) < Q)
    {z w : Bool × ℤ} (hz : z.2 ≤ (p : ℤ) + D) (hw : w.2 ≤ (p : ℤ) + D)
    (e : coord Q base z = coord Q base w) : z = w := by
  obtain ⟨s, i⟩ := z
  obtain ⟨t, j⟩ := w
  cases s <;> cases t <;> simp [coord] at hz hw e ⊢ <;> omega

private theorem coord_bounds (lower : 0 < base - 4 * (D : ℤ))
    (upper : 2 * (base + 4 * ((p : ℤ) + D)) < Q)
    {z : Bool × ℤ} (hz : -(D : ℤ) ≤ z.2 ∧ z.2 ≤ (p : ℤ) + D) :
    0 < coord Q base z ∧ coord Q base z < Q := by
  unfold coord
  split <;> omega

theorem label_injective (a : ℤ) (upper : 2 * (base + 4 * ((p : ℤ) + D)) < Q) :
    Function.Injective (b.label a Q base) := by
  intro i j h
  apply b.input_injective
  exact coord_inj upper (b.fits i.1 i.2).2 (b.fits j.1 j.2).2 (add_left_cancel h)

theorem length_injective (highParent : Bool) (upper : 2 * (base + 4 * ((p : ℤ) + D)) < Q) :
    Function.Injective (b.length Q base highParent) := by
  intro i j h
  apply b.output_injective highParent
  exact coord_inj upper (b.fits (!i.1) i.2).2 (b.fits (!j.1) j.2).2 h

theorem label_bounds (a : ℤ) (lower : 0 < base - 4 * (D : ℤ))
    (upper : 2 * (base + 4 * ((p : ℤ) + D)) < Q) (l : Bool × ι) :
    a < b.label a Q base l ∧ b.label a Q base l < a + Q := by
  have h := coord_bounds (z := b.input l) lower upper (b.fits l.1 l.2)
  unfold label
  omega

theorem length_bounds (highParent : Bool) (lower : 0 < base - 4 * (D : ℤ))
    (upper : 2 * (base + 4 * ((p : ℤ) + D)) < Q) (l : Bool × ι) :
    0 < b.length Q base highParent l ∧ b.length Q base highParent l < Q :=
  coord_bounds (z := b.output highParent l) lower upper (b.fits (!l.1) l.2)

/-- For both orientations the prescribed length is the actual absolute difference. -/
theorem edge_difference (a : ℤ) (highParent : Bool) (lower : 0 < base - 4 * (D : ℤ))
    (upper : 2 * (base + 4 * ((p : ℤ) + D)) < Q) (l : Bool × ι) :
    ((b.label a Q base l - parent a Q highParent (d l.2)).natAbs : ℤ) =
      b.length Q base highParent l := by
  have pos := (b.length_bounds highParent lower upper l).1
  have h := b.length_rule Q base highParent l
  cases highParent <;>
    simp only [label, parent, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega

end Placement

/-- The two indexed leaves at every offset receive distinct labels and lengths
in the prescribed translated block. Each of the two choices of orientation works. -/
theorem place_pairs [Fintype ι] (size : Fintype.card ι = p)
    (bound : ∀ i, -(D : ℤ) ≤ d i ∧ d i ≤ D)
    (a Q base : ℤ) (lower : 0 < base - 4 * (D : ℤ))
    (upper : 2 * (base + 4 * ((p : ℤ) + D)) < Q) :
    ∃ b : Placement d p D, Function.Injective (b.label a Q base) ∧
      (∀ s, Set.Subsingleton {j : ℤ | (D : ℤ) ≤ j ∧ j ≤ (p : ℤ) - D ∧
        (s, j) ∉ Set.range b.input}) ∧
      ∀ h : Bool, Function.Injective (b.length Q base h) ∧
        (∀ z, Placement.turn h z ∈ Set.range (b.output h) ↔ z ∈ Set.range b.input) ∧
        ∀ l, a < b.label a Q base l ∧ b.label a Q base l < a + Q ∧
          0 < b.length Q base h l ∧ b.length Q base h l < Q ∧
          ((b.label a Q base l - Placement.parent a Q h (d l.2)).natAbs : ℤ) =
            b.length Q base h l := by
  obtain ⟨b⟩ := doubled_strips size bound
  refine ⟨b, b.label_injective a upper, b.inner_holes, fun h =>
    ⟨b.length_injective h upper, b.same_holes h, fun l => ?_⟩⟩
  have h₁ := b.label_bounds a lower upper l
  have h₂ := b.length_bounds h lower upper l
  exact ⟨h₁.1, h₁.2, h₂.1, h₂.2, b.edge_difference a h lower upper l⟩

/-! ### Reversing the remaining positions in short intervals -/

private noncomputable def reverseAt (s : Finset ℤ) (x : ℤ) : ℤ :=
  if h : x ∈ s then
    let e := s.orderIsoOfFin rfl
    ↑(e (e.symm ⟨x, h⟩).rev)
  else x

private lemma reverse_mem {s : Finset ℤ} {x : ℤ} (hx : x ∈ s) : reverseAt s x ∈ s := by
  rw [reverseAt, dif_pos hx]
  exact Subtype.property _

private lemma reverse_involution {s : Finset ℤ} {x : ℤ} (hx : x ∈ s) :
    reverseAt s (reverseAt s x) = x := by
  let e := s.orderIsoOfFin rfl
  have hr : (⟨reverseAt s x, reverse_mem hx⟩ : s) = e (e.symm ⟨x, hx⟩).rev := by
    apply Subtype.ext
    change reverseAt s x = ↑(e (e.symm ⟨x, hx⟩).rev)
    rw [reverseAt, dif_pos hx]
  rw [reverseAt, dif_pos (reverse_mem hx)]
  change ↑(e (e.symm ⟨reverseAt s x, reverse_mem hx⟩).rev) = x
  rw [hr, e.symm_apply_apply, Fin.rev_rev, e.apply_symm_apply]

private lemma reverse_anti {s : Finset ℤ} {x y : ℤ} (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x < y) : reverseAt s y < reverseAt s x := by
  let e := s.orderIsoOfFin rfl
  rw [reverseAt, reverseAt, dif_pos hx, dif_pos hy]
  exact e.strictMono (Fin.rev_lt_rev.mpr (e.symm.strictMono (show (⟨x, hx⟩ : s) < ⟨y, hy⟩ from hxy)))

/-- In each class the reversal produces strictly increasing signed displacements. -/
private theorem reverse_classes (s : Finset ℤ) (f : ℤ → ℕ) {n μ : ℕ}
    (few : ∀ i ∈ s, f i < n)
    (short : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i - j ≤ μ) :
    ∃ σ : ℤ → ℤ, (∀ i ∈ s, σ i ∈ s ∧ σ (σ i) = i ∧
      -(μ : ℤ) ≤ i - σ i ∧ i - σ i ≤ μ) ∧
      ∀ e : ℤ, (s.filter fun i => i - σ i = e).card ≤ n := by
  let group (k : ℕ) := s.filter fun i => f i = k
  let σ (i : ℤ) := reverseAt (group (f i)) i
  have mem (i : ℤ) (hi : i ∈ s) : i ∈ group (f i) := mem_filter.mpr ⟨hi, rfl⟩
  have anti (i : ℤ) (hi : i ∈ s) (j : ℤ) (hj : j ∈ s)
      (hij : i < j) (hf : f i = f j) : σ j < σ i := by
    unfold σ
    rw [hf]
    exact reverse_anti (mem_filter.mpr ⟨hi, hf⟩) (mem j hj) hij
  refine ⟨σ, ?_, ?_⟩
  · intro i hi
    have hσ : σ i ∈ s ∧ f (σ i) = f i := mem_filter.mp (reverse_mem (mem i hi))
    have hrev : σ (σ i) = i := by
      change reverseAt (group (f (σ i))) (σ i) = i
      rw [hσ.2]
      exact reverse_involution (mem i hi)
    have h₁ := short i hi (σ i) hσ.1 hσ.2.symm
    have h₂ := short (σ i) hσ.1 i hi hσ.2
    exact ⟨hσ.1, hrev, by omega, h₁⟩
  · intro e
    let t := s.filter fun i => i - σ i = e
    have inj : Set.InjOn f ↑t := by
      intro i hi j hj hf
      obtain ⟨hi, ei⟩ := mem_filter.mp hi
      obtain ⟨hj, ej⟩ := mem_filter.mp hj
      rcases lt_trichotomy i j with hij | hij | hij
      · have := anti i hi j hj hij hf
        omega
      · exact hij
      · have := anti j hj i hi hij hf.symm
        omega
    have sub : t.image f ⊆ range n := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (few i (mem_filter.mp hi).1)
    simpa only [card_image_of_injOn inj, card_range] using card_le_card sub

private lemma small_quotient {a z μ : ℕ} (h : a < z * μ) : a / (μ + 1) < z := by
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_add, Nat.mul_one]
  omega

private lemma within_interval {a b μ : ℕ} (h : a / (μ + 1) = b / (μ + 1)) : a ≤ b + μ := by
  have ha := Nat.div_add_mod a (μ + 1)
  rw [h] at ha
  have hb := Nat.div_add_mod b (μ + 1)
  have hma := Nat.mod_lt a (show 0 < μ + 1 by omega)
  omega

/-- The two bands have widths at most `2D` and `2D + E`. The middle contributes
at most one further class. This applies even when the bands overlap. -/
theorem reverse_bands {s : Finset ℤ} {E μ r q : ℕ}
    (hr : D ≤ r * μ) (hq : E ≤ q * μ)
    (bounds : ∀ i ∈ s, -(D : ℤ) ≤ i ∧ i ≤ (p : ℤ) + D + E)
    (middle : Set.Subsingleton {i : ℤ | (D : ℤ) ≤ i ∧ i ≤ (p : ℤ) - D ∧ i ∈ s}) :
    ∃ σ : ℤ → ℤ, (∀ i ∈ s, σ i ∈ s ∧ σ (σ i) = i ∧
      -(μ : ℤ) ≤ i - σ i ∧ i - σ i ≤ μ) ∧
      ∀ e : ℤ, (s.filter fun i => i - σ i = e).card ≤ 4 * r + q + 1 := by
  let L (i : ℤ) := (i + D).toNat / (μ + 1)
  let R (i : ℤ) := (i - ((p : ℤ) - D) - 1).toNat / (μ + 1)
  let f (i : ℤ) := if i < D then L i else if (p : ℤ) - D < i then 2 * r + R i else 4 * r + q
  have hL (i : ℤ) (hi : i ∈ s) (h : i < D) : L i < 2 * r := by
    have := bounds i hi
    apply small_quotient
    rw [Nat.mul_assoc]
    omega
  have hR (i : ℤ) (hi : i ∈ s) (h : (p : ℤ) - D < i) : R i < 2 * r + q := by
    have := bounds i hi
    apply small_quotient
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  apply reverse_classes s f
  · intro i hi
    unfold f
    split
    · next h => have := hL i hi h; omega
    · split
      · next h => have := hR i hi h; omega
      · omega
  · intro i hi j hj he
    have bi := bounds i hi
    have bj := bounds j hj
    have ll (heq : L i = L j) : i - j ≤ μ := by
      have := within_interval (a := (i + D).toNat) (b := (j + D).toNat) heq
      omega
    have rr (h₁ : (p : ℤ) - D < i) (h₂ : (p : ℤ) - D < j)
        (heq : R i = R j) : i - j ≤ μ := by
      have := within_interval (a := (i - ((p : ℤ) - D) - 1).toNat)
        (b := (j - ((p : ℤ) - D) - 1).toNat) heq
      omega
    unfold f at he
    split at he
    · next h =>
      have := hL i hi h
      split at he
      · exact ll he
      · split at he <;> omega
    · split at he
      · next h =>
        have := hR i hi h
        split at he
        · next h' => have := hL j hj h'; omega
        · split at he
          · next h' => exact rr h h' (by omega)
          · omega
      · split at he
        · next h' => have := hL j hj h'; omega
        · split at he
          · next h' => have := hR j hj h'; omega
          · have := middle (x := i) (y := j) ⟨by omega, by omega, hi⟩ ⟨by omega, by omega, hj⟩
            omega

namespace Placement

variable (b : Placement d p D)

/-- Positions still free after placing pairs and setting aside some positions
in the extension of the block for singletons. -/
noncomputable def remaining (s : Bool) (E : ℕ) (taken : Finset ℤ) : Finset ℤ := by
  classical
  exact (Icc (-(D : ℤ)) ((p : ℤ) + D + E)).filter fun i =>
    (s, i) ∉ Set.range b.input ∧ i ∉ taken

theorem mem_remaining {s : Bool} {E : ℕ} {taken : Finset ℤ} {i : ℤ} :
    i ∈ b.remaining s E taken ↔
      (-(D : ℤ) ≤ i ∧ i ≤ (p : ℤ) + D + E) ∧ (s, i) ∉ Set.range b.input ∧ i ∉ taken := by
  classical
  simp only [remaining, mem_filter, mem_Icc]

theorem remaining_iff_output (h s : Bool) (E : ℕ) (taken : Finset ℤ) (i : ℤ) :
    i ∈ b.remaining s E taken ↔
      (-(D : ℤ) ≤ i ∧ i ≤ (p : ℤ) + D + E) ∧ turn h (s, i) ∉ Set.range (b.output h) ∧ i ∉ taken := by
  rw [b.mem_remaining, b.same_holes]

/-- A direct parent uses the signed change on the low strip and its negative on the high. -/
def direct (s : Bool) (i j : ℤ) : ℤ := if s then j - i else i - j

theorem direct_rule (a Q base : ℤ) (h s : Bool) (i j : ℤ)
    (positive : 0 < coord Q base (turn h (s, j))) :
    ((a + coord Q base (s, i) - parent a Q (!h) (direct s i j)).natAbs : ℤ) =
      coord Q base (turn h (s, j)) := by
  cases h <;> cases s <;>
    simp only [parent, coord, direct, turn, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      if_false, if_true] at positive ⊢ <;> omega

/-- Fill all remaining holes of this strip with direct donors, charging each donor
at most once per short interval. The extension can have any subset already used. -/
theorem fill_holes (s h : Bool) (taken : Finset ℤ) {E μ r q : ℕ}
    (hr : D ≤ r * μ) (hq : E ≤ q * μ)
    (a Q base : ℤ) (lower : 0 < base - 4 * (D : ℤ))
    (upper : 2 * (base + 4 * ((p : ℤ) + D + E)) < Q) :
    ∃ σ : ℤ → ℤ, Set.BijOn σ ↑(b.remaining s E taken) ↑(b.remaining s E taken) ∧
      (∀ i ∈ b.remaining s E taken,
        -(μ : ℤ) ≤ direct s i (σ i) ∧ direct s i (σ i) ≤ μ ∧
        ((a + coord Q base (s, i) - parent a Q (!h) (direct s i (σ i))).natAbs : ℤ) =
          coord Q base (turn h (s, σ i))) ∧
      ∀ e : ℤ, ((b.remaining s E taken).filter fun i => direct s i (σ i) = e).card ≤
        4 * r + q + 1 := by
  let t := b.remaining s E taken
  have fits (i : ℤ) (hi : i ∈ t) := (b.mem_remaining.mp hi).1
  have mid : Set.Subsingleton {j : ℤ | (D : ℤ) ≤ j ∧ j ≤ (p : ℤ) - D ∧ j ∈ t} := by
    apply (b.inner_holes s).anti
    rintro j ⟨h₁, h₂, hj⟩
    exact ⟨h₁, h₂, (b.mem_remaining.mp hj).2.1⟩
  obtain ⟨σ, spec, cost⟩ := reverse_bands hr hq fits mid
  refine ⟨σ, ⟨fun i hi => (spec i hi).1, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi j hj e
    exact (spec i hi).2.1.symm.trans ((congrArg σ e).trans (spec j hj).2.1)
  · intro i hi
    exact ⟨σ i, (spec i hi).1, (spec i hi).2.1⟩
  · intro i hi
    have hσ := spec i hi
    have hb := fits (σ i) hσ.1
    refine ⟨?_, ?_, direct_rule a Q base h s i (σ i) ?_⟩
    · unfold direct
      split <;> omega
    · unfold direct
      split <;> omega
    · unfold coord turn
      split <;> dsimp <;> omega
  · intro e
    cases s
    · exact cost e
    · apply le_trans _ (cost (-e))
      apply card_le_card
      intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      change σ i - i = e at he
      exact mem_filter.mpr ⟨hi, by omega⟩

end Placement

/-! ### The cycles for distant direct singletons -/

namespace Singleton

variable {r μ n i j : ℕ}

/-- Subdivide the absolute offset into at most `r` nonzero, nearly equal steps. -/
def count (r : ℕ) (x : ℤ) := min r x.natAbs

private def distance (r n i : ℕ) := i * (n / r) + min i (n % r)

private lemma distance_end (hr : 0 < r) : distance r n (min r n) = n := by
  unfold distance
  by_cases hn : n < r
  · rw [min_eq_right hn.le, Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]
    simp
  · rw [min_eq_left (le_of_not_gt hn), min_eq_right (Nat.mod_lt n hr).le]
    exact Nat.div_add_mod n r

private lemma distance_strict (hr : 0 < r) (hij : i < j) (hj : j ≤ min r n) :
    distance r n i < distance r n j := by
  unfold distance
  by_cases hn : n < r
  · rw [Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]
    simp only [Nat.mul_zero, Nat.zero_add]
    omega
  have hp : 0 < n / r := by
    by_contra! h
    have := (Nat.div_lt_iff_lt_mul hr).mp (show n / r < 1 by omega)
    rw [Nat.one_mul] at this
    omega
  have := Nat.mul_lt_mul_of_pos_right hij hp
  omega

private def step (r n i : ℕ) := n / r + if i < n % r then 1 else 0

private lemma distance_succ : distance r n (i + 1) = distance r n i + step r n i := by
  unfold step distance
  rw [Nat.add_mul, Nat.one_mul]
  split <;> omega

private lemma step_bounds (hr : 0 < r) (hn : n ≤ r * μ) (i : ℕ) :
    step r n i ≤ μ ∧ n ≤ r * step r n i + r ∧ r * step r n i ≤ n + r := by
  have ha := Nat.div_add_mod n r
  have hb := Nat.mod_lt n hr
  have hc : n / r ≤ μ := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_left h hr
    omega
  unfold step
  split
  · have : n / r ≠ μ := by
      intro e
      rw [e] at ha
      omega
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · rw [Nat.add_zero]
    omega

/-- Traverse the short steps in the direction of `x`, then use `x` to return. -/
def vertex (r : ℕ) (x : ℤ) (i : ℕ) : ℤ :=
  if 0 ≤ x then (distance r x.natAbs i : ℤ)
  else (x.natAbs : ℤ) - distance r x.natAbs i

theorem vertex_bounds (hr : 0 < r) {x : ℤ} (hi : i ≤ count r x) :
    0 ≤ vertex r x i ∧ vertex r x i ≤ x.natAbs := by
  have h : distance r x.natAbs i ≤ x.natAbs := by
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact (distance_strict hr hlt le_rfl).le.trans (distance_end hr).le
    · exact (distance_end hr).le
  unfold vertex
  split <;> omega

theorem vertex_inj (hr : 0 < r) {x : ℤ} (hi : i ≤ count r x) (hj : j ≤ count r x)
    (e : vertex r x i = vertex r x j) : i = j := by
  have eq : distance r x.natAbs i = distance r x.natAbs j := by
    unfold vertex at e
    split at e <;> omega
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((distance_strict hr hij hj).ne eq).elim
  · exact hij
  · exact ((distance_strict hr hij hi).ne eq.symm).elim

def nextIndex (r : ℕ) (x : ℤ) (i : ℕ) := if i < count r x then i + 1 else 0

def offset (r : ℕ) (x : ℤ) (i : ℕ) := vertex r x i - vertex r x (nextIndex r x i)

theorem last_offset (hr : 0 < r) (x : ℤ) : offset r x (count r x) = x := by
  unfold offset nextIndex vertex count
  rw [if_neg (lt_irrefl _), distance_end hr]
  have hz : distance r x.natAbs 0 = 0 := by simp [distance]
  rw [hz]
  split <;> omega

theorem donor_offset (hr : 0 < r) {x : ℤ} (hx : x.natAbs ≤ r * μ)
    (hi : i < count r x) :
    -(μ : ℤ) ≤ offset r x i ∧ offset r x i ≤ μ ∧
      -(r : ℤ) ≤ x + r * offset r x i ∧ x + r * offset r x i ≤ r := by
  obtain ⟨hl, hm, hu⟩ := step_bounds hr hx i
  have eq : offset r x i = if 0 ≤ x then -(step r x.natAbs i : ℤ) else (step r x.natAbs i : ℤ) := by
    unfold offset vertex nextIndex
    rw [if_pos hi, distance_succ]
    split <;> omega
  rw [eq]
  split
  · rw [mul_neg, ← Int.natCast_mul]
    omega
  · rw [← Int.natCast_mul]
    omega

variable {S : Finset ℤ}

/-- Every row indexes one cycle. The last edge of each row serves the singleton. -/
def edges (S : Finset ℤ) (r : ℕ) : Finset (ℤ × ℕ) :=
  (S ×ˢ range (r + 1)).filter fun e => e.2 ≤ count r e.1

theorem mem_edges {e : ℤ × ℕ} : e ∈ edges S r ↔ e.1 ∈ S ∧ e.2 ≤ count r e.1 := by
  have : count r e.1 ≤ r := min_le_left _ _
  simp only [edges, mem_filter, mem_product, mem_range]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩

def advance (r : ℕ) (e : ℤ × ℕ) := (e.1, nextIndex r e.1 e.2)

theorem advance_bijective (S : Finset ℤ) (r : ℕ) :
    Set.BijOn (advance r) ↑(edges S r) ↑(edges S r) := by
  constructor
  · intro e he
    rw [mem_coe, mem_edges] at he ⊢
    exact ⟨he.1, by unfold advance nextIndex; dsimp; split <;> omega⟩
  constructor
  · rintro ⟨x, i⟩ hi ⟨y, j⟩ hj e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    simp only [mem_coe, mem_edges] at hi hj
    change nextIndex r x i = nextIndex r x j at e
    unfold nextIndex at e
    congr 1
    split at e <;> split at e <;> omega
  · rintro ⟨x, i⟩ hi
    simp only [mem_coe, mem_edges] at hi
    by_cases hz : i = 0
    · exact ⟨(x, count r x), mem_edges.mpr ⟨hi.1, le_rfl⟩, by simp [advance, nextIndex, hz]⟩
    · refine ⟨(x, i - 1), mem_edges.mpr ⟨hi.1, by dsimp; omega⟩, ?_⟩
      simp [advance, nextIndex, show i - 1 < count r x by omega, Nat.sub_add_cancel (by omega : 1 ≤ i)]

theorem singleton_edges (S : Finset ℤ) (hr : 0 < r) :
    (∀ x ∈ S, (x, count r x) ∈ edges S r) ∧
      Set.BijOn (fun e => offset r e.1 e.2)
        {e : ℤ × ℕ | e ∈ edges S r ∧ e.2 = count r e.1} ↑S := by
  have hl (x : ℤ) (hx : x ∈ S) : (x, count r x) ∈ edges S r := mem_edges.mpr ⟨hx, le_rfl⟩
  refine ⟨hl, ?_, ?_, ?_⟩
  · rintro ⟨x, i⟩ ⟨he, hi⟩
    change i = count r x at hi
    subst i
    simpa only [last_offset hr, mem_coe] using (mem_edges.mp he).1
  · rintro ⟨x, i⟩ ⟨_, hi⟩ ⟨y, j⟩ ⟨_, hj⟩ e
    change i = count r x at hi
    change j = count r y at hj
    subst i j
    simp only [last_offset hr] at e
    rw [e]
  · intro x hx
    exact ⟨(x, count r x), ⟨hl x hx, rfl⟩, last_offset hr x⟩

/-- For a fixed donor, the singleton offset lies in an interval of `2r+1` integers.
There are at most `r` possible edges of the cycle before its last step. -/
theorem donor_budget (hr : 0 < r) (hs : ∀ x ∈ S, x.natAbs ≤ r * μ) (e : ℤ) :
    ((edges S r).filter fun z => z.2 < count r z.1 ∧ offset r z.1 z.2 = e).card ≤
      r * (2 * r + 1) := by
  let interval := Icc (-(r : ℤ) - r * e) ((r : ℤ) - r * e)
  have hc : interval.card = 2 * r + 1 := by
    unfold interval
    rw [Int.card_Icc]
    omega
  have sub : ((edges S r).filter fun z => z.2 < count r z.1 ∧ offset r z.1 z.2 = e)
      ⊆ interval ×ˢ range r := by
    intro z hz
    obtain ⟨hz, hi, he⟩ := mem_filter.mp hz
    have hb := donor_offset hr (hs z.1 (mem_edges.mp hz).1) hi
    rw [he] at hb
    exact mem_product.mpr ⟨mem_Icc.mpr (by omega), mem_range.mpr (hi.trans_le (min_le_left _ _))⟩
  apply (card_le_card sub).trans
  rw [card_product, hc, card_range, Nat.mul_comm]

/-- A translated vertex of a singleton cycle. -/
def pos (r : ℕ) (t : ℤ → ℤ) (e : ℤ × ℕ) := t e.1 + vertex r e.1 e.2

private theorem translates (S : Finset ℤ) (r : ℕ) (J : Finset ℤ)
    (room : S.card * (r + 1) * (r + 1) < J.card) :
    ∃ t : ℤ → ℤ, (∀ x ∈ S, t x ∈ J) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ i ≤ r, ∀ j ≤ r, pos r t (x, i) ≠ pos r t (y, j) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert x S hx ih =>
    have hroom : S.card * (r + 1) * (r + 1) < J.card :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (card_le_card (subset_insert x S)))) room
    obtain ⟨t, ht, disjoint⟩ := ih hroom
    let bad := ((S ×ˢ range (r + 1)) ×ˢ range (r + 1)).image
      fun z => pos r t z.1 - vertex r x z.2
    have few : bad.card < J.card := by
      apply lt_of_le_of_lt card_image_le
      rw [card_product, card_product, card_range]
      exact hroom
    obtain ⟨v, hv, good⟩ := exists_mem_notMem_of_card_lt_card few
    let u := Function.update t x v
    have ux : u x = v := Function.update_self ..
    have uy (y : ℤ) (hy : y ∈ S) : u y = t y :=
      Function.update_of_ne (show y ≠ x from fun e => hx (e ▸ hy)) ..
    have pu (y : ℤ) (hy : y ∈ S) (i : ℕ) : pos r u (y, i) = pos r t (y, i) := by
      simp [pos, uy y hy]
    have ok (y : ℤ) (hy : y ∈ S) (i j : ℕ) (hi : i ≤ r) (hj : j ≤ r) :
        pos r u (x, i) ≠ pos r u (y, j) := by
      intro he
      rw [pu y hy] at he
      apply good
      refine mem_image.mpr ⟨((y, j), i), mem_product.mpr
        ⟨mem_product.mpr ⟨hy, mem_range.mpr (by dsimp; omega)⟩, mem_range.mpr (by dsimp; omega)⟩, ?_⟩
      change pos r t (y, j) - vertex r x i = v
      rw [← he]
      simp [pos, ux]
    refine ⟨u, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact ux.symm ▸ hv
      · rw [uy y hy]
        exact ht y hy
    · intro y hy z hz hne i hi j hj
      rcases mem_insert.mp hy with rfl | hy' <;> rcases mem_insert.mp hz with rfl | hz'
      · exact (hne rfl).elim
      · exact ok z hz' i j hi hj
      · exact (ok y hy' j i hj hi).symm
      · rw [pu y hy', pu z hz']
        exact disjoint y hy' z hz' hne i hi j hj

/-- Extent of the extra interval in a block. -/
def extra (r D : ℕ) := 100 * r ^ 2 * D

private lemma room_for_translates (hd : 0 < D) (hr : 0 < r)
    (hs : ∀ x ∈ S, x.natAbs ≤ D) :
    S.card * (r + 1) * (r + 1) + D < extra r D := by
  have sub : S ⊆ Icc (-(D : ℤ)) (D : ℤ) := by
    intro x hx
    have := hs x hx
    exact mem_Icc.mpr (by omega)
  have hc := card_le_card sub
  rw [Int.card_Icc] at hc
  have hD : D ≤ r ^ 2 * D := by
    exact (Nat.one_mul D).symm.le.trans (Nat.mul_le_mul_right _ (Nat.pow_pos hr))
  calc
    _ ≤ 3 * D * (2 * r) * (2 * r) + D :=
      Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) _
    _ = 12 * (r ^ 2 * D) + D := by ring
    _ < 100 * (r ^ 2 * D) := by omega
    _ = extra r D := by rw [extra, Nat.mul_assoc]

/-- The translates fit in the extra depths of the block. -/
structure Packing (S : Finset ℤ) (r p D : ℕ) where
  t : ℤ → ℤ
  span : ∀ e ∈ edges S r, (p : ℤ) + D < pos r t e ∧ pos r t e ≤ (p : ℤ) + D + extra r D
  distinct : Set.InjOn (pos r t) ↑(edges S r)

theorem pack (p : ℕ) (hd : 0 < D) (hr : 0 < r) (hs : ∀ x ∈ S, x.natAbs ≤ D) :
    Nonempty (Packing S r p D) := by
  let J := Ioc ((p : ℤ) + D) ((p : ℤ) + extra r D)
  have room : S.card * (r + 1) * (r + 1) < J.card := by
    have := room_for_translates hd hr hs
    unfold J
    rw [Int.card_Ioc]
    omega
  obtain ⟨t, ht, sep⟩ := translates S r J room
  refine ⟨t, ?_, ?_⟩
  · intro e he
    obtain ⟨hx, hi⟩ := mem_edges.mp he
    have h₁ := vertex_bounds hr hi
    have h₂ := hs e.1 hx
    have h₃ := mem_Ioc.mp (ht e.1 hx)
    unfold pos
    omega
  · rintro ⟨x, i⟩ hi ⟨y, j⟩ hj e
    simp only [mem_coe, mem_edges] at hi hj
    by_cases h : x = y
    · subst y
      change t x + vertex r x i = t x + vertex r x j at e
      exact congrArg (Prod.mk x) (vertex_inj hr hi.2 hj.2 (add_left_cancel e))
    exact (sep x hi.1 y hj.1 h i (hi.2.trans (min_le_left _ _))
      j (hj.2.trans (min_le_left _ _)) e).elim

end Singleton

/-! ### A full block of the two strips -/

open Singleton
variable {S : Finset ℤ} {r μ : ℕ}

def reserved (c : Packing S r p D) (s : Bool) : Finset ℤ :=
  if s then ∅ else (edges S r).image (pos r c.t)

noncomputable def holes (b : Placement d p D) (c : Packing S r p D) (s : Bool) :=
  b.remaining s (extra r D) (reserved c s)

/-- Data for a full block. Its three parts are pairs, cycles, and reversals. -/
structure Block (d : ι → ℤ) (p D : ℕ) (S : Finset ℤ) (r μ : ℕ) where
  pairs : Placement d p D
  cycles : Packing S r p D
  rev : Bool → ℤ → ℤ
  perm : ∀ s, Set.BijOn (rev s) ↑(holes pairs cycles s) ↑(holes pairs cycles s)
  near : ∀ s i, i ∈ holes pairs cycles s →
    -(μ : ℤ) ≤ Placement.direct s i (rev s i) ∧ Placement.direct s i (rev s i) ≤ μ
  cost : ∀ s e, ((holes pairs cycles s).filter fun i => Placement.direct s i (rev s i) = e).card
    ≤ 4 * r + 100 * r ^ 3 + 1

theorem make_block [Fintype ι] (size : Fintype.card ι = p)
    (bound : ∀ i, -(D : ℤ) ≤ d i ∧ d i ≤ D) (hs : ∀ x ∈ S, x.natAbs ≤ D)
    (hd : 0 < D) (hr : 0 < r) (scale : D ≤ r * μ)
    (Q base : ℤ) (lower : 0 < base - 4 * (D : ℤ))
    (upper : 2 * (base + 4 * ((p : ℤ) + D + extra r D)) < Q) :
    Nonempty (Block d p D S r μ) := by
  obtain ⟨b⟩ := doubled_strips size bound
  obtain ⟨c⟩ := pack p hd hr hs
  have hq : extra r D ≤ (100 * r ^ 3) * μ := by
    calc
      _ ≤ 100 * r ^ 2 * (r * μ) := Nat.mul_le_mul_left _ scale
      _ = _ := by ring
  choose σ hσ using fun s => b.fill_holes s true (reserved c s) scale hq 0 Q base lower upper
  exact ⟨b, c, σ, fun s => (hσ s).1,
    fun s i hi => ⟨((hσ s).2.1 i hi).1, ((hσ s).2.1 i hi).2.1⟩, fun s => (hσ s).2.2⟩

namespace Block

inductive Leaf (ι : Type*) where
  | pair (u : Bool × ι)
  | cycle (e : ℤ × ℕ)
  | hole (s : Bool) (k : ℤ)

variable (A : Block d p D S r μ)

def window (p D r : ℕ) : Set (Bool × ℤ) :=
  {z | -(D : ℤ) ≤ z.2 ∧ z.2 ≤ (p : ℤ) + D + extra r D}

def active : Set (Leaf ι) := fun l =>
  match l with
  | .pair _ => True
  | .cycle e => e ∈ edges S r
  | .hole s k => k ∈ holes A.pairs A.cycles s

def input : Leaf ι → Bool × ℤ
  | .pair u => A.pairs.input u
  | .cycle e => (false, pos r A.cycles.t e)
  | .hole s k => (s, k)

private theorem mem_reserved (s : Bool) (k : ℤ) :
    k ∈ reserved A.cycles s ↔ ∃ e ∈ edges S r, A.input (.cycle e) = (s, k) := by
  cases s <;> simp [reserved, input]

private theorem hole_iff (s : Bool) (k : ℤ) :
    Leaf.hole s k ∈ A.active ↔ (s, k) ∈ window p D r ∧
      (s, k) ∉ Set.range A.pairs.input ∧ k ∉ reserved A.cycles s :=
  A.pairs.mem_remaining

private theorem separate (u : Bool × ι) (e : ℤ × ℕ) (he : e ∈ edges S r) :
    A.input (.pair u) ≠ A.input (.cycle e) := by
  intro h
  have hu := A.pairs.fits u.1 u.2
  have hv := A.cycles.span e he
  have eq : A.pairs.pos u.1 u.2 = pos r A.cycles.t e := congrArg Prod.snd h
  omega

private theorem free_pair (s : Bool) (k : ℤ) (hk : Leaf.hole s k ∈ A.active)
    (u : Bool × ι) : A.input (.pair u) ≠ A.input (.hole s k) :=
  fun h => ((A.hole_iff s k).mp hk).2.1 ⟨u, h⟩

private theorem free_cycle (s : Bool) (k : ℤ) (hk : Leaf.hole s k ∈ A.active)
    (e : ℤ × ℕ) (he : e ∈ edges S r) : A.input (.cycle e) ≠ A.input (.hole s k) :=
  fun h => ((A.hole_iff s k).mp hk).2.2 ((A.mem_reserved s k).mpr ⟨e, he, h⟩)

theorem input_bijective : Set.BijOn A.input A.active (window p D r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    cases l with
    | pair u =>
      have h := A.pairs.fits u.1 u.2
      exact ⟨h.1, h.2.trans (by omega)⟩
    | cycle e =>
      have h := A.cycles.span e hl
      exact ⟨show -(D : ℤ) ≤ pos r A.cycles.t e by omega, h.2⟩
    | hole s k => exact ((A.hole_iff s k).mp hl).1
  · intro l hl l' hl' h
    cases l with
    | pair u =>
      cases l' with
      | pair v => exact congrArg Leaf.pair (A.pairs.input_injective h)
      | cycle e => exact (A.separate u e hl' h).elim
      | hole s k => exact (A.free_pair s k hl' u h).elim
    | cycle e =>
      cases l' with
      | pair u => exact (A.separate u e hl h.symm).elim
      | cycle e' => exact congrArg Leaf.cycle (A.cycles.distinct hl hl' (congrArg Prod.snd h))
      | hole s k => exact (A.free_cycle s k hl' e hl h).elim
    | hole s k =>
      cases l' with
      | pair u => exact (A.free_pair s k hl u h.symm).elim
      | cycle e => exact (A.free_cycle s k hl e hl' h.symm).elim
      | hole s' k' =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rfl
  · rintro ⟨s, k⟩ hk
    by_cases h : (s, k) ∈ Set.range A.pairs.input
    · obtain ⟨u, hu⟩ := h
      exact ⟨.pair u, trivial, hu⟩
    by_cases h' : k ∈ reserved A.cycles s
    · obtain ⟨e, he, eq⟩ := (A.mem_reserved s k).mp h'
      exact ⟨.cycle e, he, eq⟩
    exact ⟨.hole s k, (A.hole_iff s k).mpr ⟨hk, h, h'⟩, rfl⟩

def shift : Leaf ι → Leaf ι
  | .pair u => .pair (!u.1, u.2)
  | .cycle e => .cycle (advance r e)
  | .hole s k => .hole s (A.rev s k)

theorem shift_bijective : Set.BijOn A.shift A.active A.active := by
  have hc := advance_bijective S r
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    cases l with
    | pair _ => exact trivial
    | cycle e => exact hc.mapsTo hl
    | hole s k => exact (A.perm s).mapsTo hl
  · intro l hl l' hl' h
    cases l <;> cases l' <;> simp [shift] at h
    · exact congrArg Leaf.pair (Prod.ext h.1 h.2)
    · exact congrArg Leaf.cycle (hc.injOn hl hl' h)
    · obtain ⟨rfl, h⟩ := h
      exact congrArg (Leaf.hole _) ((A.perm _).injOn hl hl' h)
  · intro l hl
    cases l with
    | pair u => exact ⟨.pair (!u.1, u.2), trivial, by simp [shift]⟩
    | cycle e =>
      obtain ⟨v, hv, he⟩ := hc.surjOn hl
      exact ⟨.cycle v, hv, congrArg Leaf.cycle he⟩
    | hole s k =>
      obtain ⟨v, hv, he⟩ := (A.perm s).surjOn hl
      exact ⟨.hole s v, hv, congrArg (Leaf.hole s) he⟩

def output (h : Bool) (l : Leaf ι) : Bool × ℤ := Placement.turn h (A.input (A.shift l))

theorem output_bijective (h : Bool) : Set.BijOn (A.output h) A.active (window p D r) := by
  have turn : Set.BijOn (Placement.turn h) (window p D r) (window p D r) := by
    refine ⟨fun _ hx => hx, (Placement.turn_injective h).injOn, ?_⟩
    rintro ⟨s, k⟩ hk
    exact ⟨Placement.turn h (s, k), hk, by cases h <;> simp [Placement.turn]⟩
  exact turn.comp (A.input_bijective.comp A.shift_bijective)

def parentHigh (h : Bool) : Leaf ι → Bool
  | .pair _ => h
  | .cycle _ => !h
  | .hole _ _ => !h

def amount : Leaf ι → ℤ
  | .pair u => d u.2
  | .cycle e => offset r e.1 e.2
  | .hole s k => Placement.direct s k (A.rev s k)

def isDonor (r : ℕ) : Leaf ι → Prop
  | .pair _ => False
  | .cycle e => e.2 < count r e.1
  | .hole _ _ => True

private def cycleCharges (S : Finset ℤ) (r : ℕ) (e : ℤ) :=
  (edges S r).filter fun z => z.2 < count r z.1 ∧ offset r z.1 z.2 = e

private noncomputable def holeCharges (s : Bool) (e : ℤ) :=
  (holes A.pairs A.cycles s).filter fun i => Placement.direct s i (A.rev s i) = e

/-- Every charged leaf is an actual edge of the assignment. -/
noncomputable def charges (e : ℤ) : Finset (Leaf ι) := by
  classical
  exact (cycleCharges S r e).image Leaf.cycle ∪
    (A.holeCharges false e).image (Leaf.hole false) ∪
    (A.holeCharges true e).image (Leaf.hole true)

theorem mem_charges (e : ℤ) (l : Leaf ι) :
    l ∈ A.charges e ↔ l ∈ A.active ∧ isDonor r l ∧ A.amount l = e := by
  classical
  cases l with
  | pair _ => simp [charges, isDonor]
  | cycle z =>
    simp [charges, cycleCharges, isDonor, amount]
    exact fun _ _ => Iff.rfl
  | hole s k =>
    cases s <;> simp [charges, holeCharges, isDonor, amount] <;> exact fun _ => Iff.rfl

theorem charge_bound (hr : 0 < r) (hs : ∀ x ∈ S, x.natAbs ≤ r * μ) (e : ℤ) :
    (A.charges e).card ≤ 213 * r ^ 3 := by
  classical
  unfold charges
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) card_image_le).trans
  apply (Nat.add_le_add (Nat.add_le_add card_image_le card_image_le) le_rfl).trans
  have hc : (cycleCharges S r e).card ≤ r * (2 * r + 1) := donor_budget hr hs e
  have h₀ : (A.holeCharges false e).card ≤ 4 * r + 100 * r ^ 3 + 1 := A.cost false e
  have h₁ : (A.holeCharges true e).card ≤ 4 * r + 100 * r ^ 3 + 1 := A.cost true e
  have h₂ : r ^ 2 ≤ r ^ 3 := Nat.pow_le_pow_right hr (by decide)
  have h₃ : r ≤ r ^ 3 := Nat.le_self_pow (by decide) _
  rw [show r * (2 * r + 1) = 2 * r ^ 2 + r by ring] at hc
  omega

theorem charge_spec (hr : 0 < r) (hs : ∀ x ∈ S, x.natAbs ≤ r * μ)
    {l : Leaf ι} (hl : l ∈ A.active) (hd : isDonor r l) :
    -(μ : ℤ) ≤ A.amount l ∧ A.amount l ≤ μ := by
  cases l with
  | pair _ => exact False.elim hd
  | cycle e =>
    have h := donor_offset hr (hs e.1 (mem_edges.mp hl).1) (show e.2 < count r e.1 from hd)
    exact ⟨h.1, h.2.1⟩
  | hole s k => exact A.near s k hl

/-- Precisely the pairs and the final edge of each cycle are prescribed. -/
theorem prescribed (hr : 0 < r) (l : Leaf ι) :
    (l ∈ A.active ∧ ¬isDonor r l) ↔
      (∃ u, l = .pair u ∧ A.amount l = d u.2) ∨
      ∃ x ∈ S, l = .cycle (x, count r x) ∧ A.amount l = x := by
  constructor
  · intro hl
    cases l with
    | pair u => exact Or.inl ⟨u, rfl, rfl⟩
    | cycle e =>
      have h := mem_edges.mp hl.1
      have he : e.2 = count r e.1 := le_antisymm h.2 (le_of_not_gt hl.2)
      refine Or.inr ⟨e.1, h.1, congrArg Leaf.cycle (Prod.ext rfl he), ?_⟩
      exact (congrArg (offset r e.1) he).trans (last_offset hr _)
    | hole _ _ => exact (hl.2 trivial).elim
  · rintro (⟨u, rfl, _⟩ | ⟨x, hx, rfl, _⟩)
    · exact ⟨trivial, id⟩
    · exact ⟨mem_edges.mpr ⟨hx, le_rfl⟩, lt_irrefl _⟩

def label (a Q base : ℤ) (l : Leaf ι) : ℤ :=
  a + Placement.coord Q base (A.input l)

def length (Q base : ℤ) (h : Bool) (l : Leaf ι) : ℤ :=
  Placement.coord Q base (A.output h l)

variable {Q base : ℤ}

private theorem positions_injective
    (upper : 2 * (base + 4 * ((p : ℤ) + D + extra r D)) < Q) :
    Set.InjOn (Placement.coord Q base) (window p D r) := by
  intro z hz w hw h
  have h₁ := hz.2
  have h₂ := hw.2
  exact Placement.coord_inj (p := p + extra r D) (D := D) (by omega)
    (by omega) (by omega) h

theorem label_bijective (a : ℤ) (upper : 2 * (base + 4 * ((p : ℤ) + D + extra r D)) < Q) :
    Set.BijOn (A.label a Q base) A.active
      ((fun z => a + Placement.coord Q base z) '' window p D r) := by
  have inj : Set.InjOn (fun z => a + Placement.coord Q base z) (window p D r) :=
    fun _ hi _ hj e => positions_injective upper hi hj (add_left_cancel e)
  exact inj.bijOn_image.comp A.input_bijective

theorem length_bijective (h : Bool) (upper : 2 * (base + 4 * ((p : ℤ) + D + extra r D)) < Q) :
    Set.BijOn (A.length Q base h) A.active
      (Placement.coord Q base '' window p D r) :=
  (positions_injective upper).bijOn_image.comp (A.output_bijective h)

theorem edge_difference (a : ℤ) (h : Bool) (lower : 0 < base - 4 * (D : ℤ))
    (upper : 2 * (base + 4 * ((p : ℤ) + D + extra r D)) < Q)
    (l : Leaf ι) (hl : l ∈ A.active) :
    ((A.label a Q base l - Placement.parent a Q (parentHigh h l) (A.amount l)).natAbs : ℤ) =
      A.length Q base h l := by
  have fit := (A.output_bijective h).mapsTo hl
  have pos' : 0 < A.length Q base h l := by
    have h₁ := fit.1
    have h₂ := fit.2
    exact (Placement.coord_bounds (p := p + extra r D) (z := A.output h l)
      lower (by omega) ⟨h₁, by omega⟩).1
  cases l with
  | pair u => exact A.pairs.edge_difference a h lower (by omega) u
  | cycle e =>
    have eq : A.amount (.cycle e) =
        Placement.direct false (pos r A.cycles.t e) (pos r A.cycles.t (advance r e)) := by
      simp [amount, Placement.direct, pos, advance, offset]
    rw [eq]
    exact Placement.direct_rule a Q base h false _ _ pos'
  | hole s k => exact Placement.direct_rule a Q base h s k (A.rev s k) pos'

/-! The two parities passed to the remaining walk. -/

private def slots (p D r : ℕ) :=
  (univ : Finset Bool) ×ˢ Icc (-(D : ℤ)) ((p : ℤ) + D + extra r D)

private lemma coe_slots : (↑(slots p D r) : Set (Bool × ℤ)) = window p D r := by
  ext z
  simp [slots, window]

private theorem active_finite : A.active.Finite := by
  apply A.input_bijective.finite_iff_finite.mpr
  rw [← coe_slots]
  exact (slots p D r).finite_toSet

noncomputable def items := A.active_finite.toFinset

theorem mem_items (l : Leaf ι) : l ∈ A.items ↔ l ∈ A.active :=
  A.active_finite.mem_toFinset

theorem count_items : A.items.card = 2 * (p + 2 * D + extra r D + 1) := by
  have bij : Set.BijOn A.input ↑A.items ↑(slots p D r) := by
    rw [items, Set.Finite.coe_toFinset, coe_slots]
    exact A.input_bijective
  rw [bij.finsetCard_eq, slots, card_product, card_univ, Fintype.card_bool, Int.card_Icc]
  omega

theorem count_opposite [Fintype ι] (size : Fintype.card ι = p) (h : Bool) :
    (A.items.filter fun l => parentHigh h l = h).card = 2 * p := by
  classical
  have he : (A.items.filter fun l => parentHigh h l = h) =
      (univ : Finset (Bool × ι)).image Leaf.pair := by
    ext l
    rw [mem_filter, mem_items]
    cases l with
    | pair u =>
      exact ⟨fun _ => mem_image.mpr ⟨u, mem_univ _, rfl⟩, fun _ => ⟨trivial, rfl⟩⟩
    | cycle _ => cases h <;> simp [parentHigh]
    | hole _ _ => cases h <;> simp [parentHigh]
  rw [he, card_image_of_injective _ (fun _ _ e => Leaf.pair.inj e), card_univ,
    Fintype.card_prod, Fintype.card_bool, size]

theorem count_direct [Fintype ι] (size : Fintype.card ι = p) (h : Bool) :
    (A.items.filter fun l => parentHigh h l ≠ h).card = 2 * (2 * D + extra r D + 1) := by
  have he := A.items.filter_card_add_filter_neg_card_eq_card (fun l => parentHigh h l = h)
  rw [A.count_opposite size h, A.count_items] at he
  change 2 * p + (A.items.filter fun l => parentHigh h l ≠ h).card =
    2 * (p + 2 * D + extra r D + 1) at he
  omega

private def correction (l : Leaf ι) := if (A.input l).1 then A.amount l else 0

private lemma change_of_depth (l : Leaf ι) :
    A.amount l = (A.input l).2 - (A.input (A.shift l)).2 + 2 * A.correction l := by
  cases l with
  | pair u =>
    obtain ⟨s, i⟩ := u
    cases s <;> simp [correction, input, shift, amount, Placement.input, A.pairs.high]
    omega
  | cycle e => simp [correction, input, shift, amount, pos, advance, offset]
  | hole s k =>
    cases s <;> simp [correction, input, shift, amount, Placement.direct]
    omega

theorem even_offset_sum : (2 : ℤ) ∣ ∑ l ∈ A.items, A.amount l := by
  have bij : Set.BijOn A.shift ↑A.items ↑A.items := by
    rw [items, Set.Finite.coe_toFinset]
    exact A.shift_bijective
  have eq : ∑ l ∈ A.items, (A.input (A.shift l)).2 = ∑ l ∈ A.items, (A.input l).2 :=
    sum_nbij A.shift bij.mapsTo bij.injOn bij.surjOn (fun _ _ => rfl)
  refine ⟨∑ l ∈ A.items, A.correction l, ?_⟩
  calc
    _ = ∑ l ∈ A.items, ((A.input l).2 - (A.input (A.shift l)).2 + 2 * A.correction l) :=
      sum_congr rfl fun l _ => A.change_of_depth l
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, eq, sub_self, zero_add, mul_sum]

end Block

/-- Fill one entire block. The pair offsets `d` may repeat, the singletons form
a set `S`. For `h = true` the pairs have high parents. For `h = false` they have
low parents. Every other leaf comes from a direct donor within the indicated budget. -/
theorem distant_block [Fintype ι] (size : Fintype.card ι = p)
    (bound : ∀ i, -(D : ℤ) ≤ d i ∧ d i ≤ D) (hs : ∀ x ∈ S, x.natAbs ≤ D)
    (hd : 0 < D) (hr : 0 < r) (scale : D ≤ r * μ)
    (a Q base : ℤ) (lower : 0 < base - 4 * (D : ℤ))
    (upper : 2 * (base + 4 * ((p : ℤ) + D + extra r D)) < Q) :
    ∃ A : Block d p D S r μ,
      (∀ l, (l ∈ A.active ∧ ¬Block.isDonor r l) ↔
        (∃ u, l = .pair u ∧ A.amount l = d u.2) ∨
        ∃ x ∈ S, l = .cycle (x, count r x) ∧ A.amount l = x) ∧
      (∀ l ∈ A.active, Block.isDonor r l → -(μ : ℤ) ≤ A.amount l ∧ A.amount l ≤ μ) ∧
      (∀ e, (A.charges e).card ≤ 213 * r ^ 3 ∧
        ∀ l, l ∈ A.charges e ↔ l ∈ A.active ∧ Block.isDonor r l ∧ A.amount l = e) ∧
      (2 : ℤ) ∣ (∑ l ∈ A.items, A.amount l) ∧
      Set.BijOn (A.label a Q base) A.active
        ((fun z => a + Placement.coord Q base z) '' Block.window p D r) ∧
      ∀ h : Bool,
        (A.items.filter fun l => Block.parentHigh h l = h).card = 2 * p ∧
        (A.items.filter fun l => Block.parentHigh h l ≠ h).card = 2 * (2 * D + extra r D + 1) ∧
        Set.BijOn (A.length Q base h) A.active
          (Placement.coord Q base '' Block.window p D r) ∧
        ∀ l ∈ A.active,
          ((A.label a Q base l - Placement.parent a Q (Block.parentHigh h l) (A.amount l)).natAbs : ℤ)
            = A.length Q base h l := by
  obtain ⟨A⟩ := make_block size bound hs hd hr scale Q base lower upper
  have hs' (x : ℤ) (hx : x ∈ S) : x.natAbs ≤ r * μ := (hs x hx).trans scale
  exact ⟨A, A.prescribed hr, fun _ => A.charge_spec hr hs',
    fun e => ⟨A.charge_bound hr hs' e, A.mem_charges e⟩,
    A.even_offset_sum, A.label_bijective a upper, fun h => ⟨A.count_opposite size h,
      A.count_direct size h, A.length_bijective h upper, A.edge_difference a h lower upper⟩⟩

/-! ### Placing the two blocks consecutively -/

def width (p D r : ℕ) := p + 2 * D + extra r D + 1

/-- Every class contains space for both blocks, even when either set of pairs is empty.
The lower bound counts only the distant pairs and the guaranteed donor supply. -/
theorem room_for_blocks {p' n : ℕ} (hr : 0 < r) (scale : D ≤ r * μ)
    (supply : 2 * (p + p') + (4 * μ + 2) * (100000 * r ^ 3) ≤ 2 * n) :
    width p D r + width p' D r ≤ n := by
  have hr₃ : 0 < r ^ 3 := Nat.pow_pos hr
  have hD : D ≤ μ * r ^ 3 := by
    rw [Nat.mul_comm] at scale
    exact scale.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
  have hE : extra r D ≤ 100 * (μ * r ^ 3) := by
    calc
      _ ≤ 100 * r ^ 2 * (r * μ) := Nat.mul_le_mul_left _ scale
      _ = _ := by ring
  rw [show (4 * μ + 2) * (100000 * r ^ 3) =
    400000 * (μ * r ^ 3) + 200000 * r ^ 3 by ring] at supply
  unfold width
  omega

def stripSegment (Q start : ℤ) (w : ℕ) : Set ℤ :=
  {y | ∃ k : ℤ, 0 ≤ k ∧ k < w ∧ (y = start + 4 * k ∨ y = Q - (start + 4 * k))}

theorem translated_segment (p D r : ℕ) (Q start : ℤ) :
    Placement.coord Q (start + 4 * D) '' Block.window p D r = stripSegment Q start (width p D r) := by
  ext y
  constructor
  · rintro ⟨⟨s, i⟩, hi, rfl⟩
    change -(D : ℤ) ≤ i ∧ i ≤ (p : ℤ) + D + extra r D at hi
    refine ⟨i + D, by omega, by unfold width; omega, ?_⟩
    cases s <;> simp [Placement.coord] <;> omega
  · rintro ⟨k, hk, hk', h | h⟩
    · refine ⟨(false, k - D), ?_, by simp [Placement.coord]; omega⟩
      unfold width at hk'
      exact ⟨by dsimp; omega, by dsimp; omega⟩
    · refine ⟨(true, k - D), ?_, by simp [Placement.coord]; omega⟩
      unfold width at hk'
      exact ⟨by dsimp; omega, by dsimp; omega⟩

namespace Block

variable (A : Block d p D S r μ)

/-- A solution in a given orientation based at the first actual depth `start`. -/
structure Fills (a Q start : ℤ) (h : Bool) : Prop where
  labels : Set.BijOn (A.label a Q (start + 4 * D)) A.active
    ((fun x => a + x) '' stripSegment Q start (width p D r))
  lengths : Set.BijOn (A.length Q (start + 4 * D) h) A.active
    (stripSegment Q start (width p D r))
  actual : ∀ l ∈ A.active,
    ((A.label a Q (start + 4 * D) l - Placement.parent a Q (parentHigh h l) (A.amount l)).natAbs : ℤ)
      = A.length Q (start + 4 * D) h l
  close : ∀ l ∈ A.active, isDonor r l → -(μ : ℤ) ≤ A.amount l ∧ A.amount l ≤ μ
  left : ∀ e, (A.charges e).card + 10 ≤ 100000 * r ^ 3
  opposite : (A.items.filter fun l => parentHigh h l = h).card = 2 * p
  direct : (A.items.filter fun l => parentHigh h l ≠ h).card = 2 * (2 * D + extra r D + 1)
  even : (2 : ℤ) ∣ ∑ l ∈ A.items, A.amount l

theorem fits_segment [Fintype ι] (size : Fintype.card ι = p)
    (bound : ∀ i, -(D : ℤ) ≤ d i ∧ d i ≤ D) (hs : ∀ x ∈ S, x.natAbs ≤ D)
    (hd : 0 < D) (hr : 0 < r) (scale : D ≤ r * μ)
    (a Q start : ℤ) (h : Bool) (lower : 0 < start)
    (upper : 2 * (start + 4 * ((width p D r : ℤ) - 1)) < Q) :
    ∃ B : Block d p D S r μ, B.Fills a Q start h := by
  have hu : 2 * (start + 4 * D + 4 * ((p : ℤ) + D + extra r D)) < Q := by
    unfold width at upper
    omega
  obtain ⟨B, _, close, cost, even, lab, spec⟩ :=
    distant_block size bound hs hd hr scale a Q (start + 4 * D) (by omega) hu
  obtain ⟨opposite, direct, len, actual⟩ := spec h
  refine ⟨B, ?_, ?_, actual, close, ?_, opposite, direct, even⟩
  · rw [← translated_segment, Set.image_image]
    exact lab
  · rw [← translated_segment]
    exact len
  · intro e
    have := (cost e).1
    have : 0 < r ^ 3 := Nat.pow_pos hr
    omega

end Block

/-- In the first block the high parents supply pairs and the low parents supply
singletons and donors. In the second block the roles reverse. The segments of
free coordinates filled by these two assignments are disjoint. -/
theorem two_blocks {κ : Type*} [Fintype ι] [Fintype κ] {d' : κ → ℤ} {S' : Finset ℤ}
    {n p' : ℕ} (size : Fintype.card ι = p) (size' : Fintype.card κ = p')
    (bound : ∀ i, -(D : ℤ) ≤ d i ∧ d i ≤ D) (bound' : ∀ i, -(D : ℤ) ≤ d' i ∧ d' i ≤ D)
    (hs : ∀ x ∈ S, x.natAbs ≤ D) (hs' : ∀ x ∈ S', x.natAbs ≤ D)
    (hd : 0 < D) (hr : 0 < r) (scale : D ≤ r * μ)
    (supply : 2 * (p + p') + (4 * μ + 2) * (100000 * r ^ 3) ≤ 2 * n)
    (a Q start : ℤ) (lower : 0 < start) (upper : 2 * (start + 4 * ((n : ℤ) - 1)) < Q) :
    width p D r + width p' D r ≤ n ∧
      Disjoint (stripSegment Q start (width p D r))
        (stripSegment Q (start + 4 * width p D r) (width p' D r)) ∧
      ∃ (A : Block d p D S r μ) (B : Block d' p' D S' r μ),
        A.Fills a Q start true ∧ B.Fills a Q (start + 4 * width p D r) false := by
  have room := room_for_blocks hr scale supply
  refine ⟨room, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro y ⟨i, hi, hi', ei⟩ ⟨j, hj, hj', ej⟩
    omega
  · obtain ⟨A, hA⟩ := Block.fits_segment size bound hs hd hr scale a Q start true lower (by omega)
    obtain ⟨B, hB⟩ := Block.fits_segment size' bound' hs' hd hr scale a Q
      (start + 4 * width p D r) false (by omega) (by omega)
    exact ⟨A, B, hA, hB⟩

#print axioms two_blocks
#print axioms distant_block
#print axioms place_pairs

end Cut.Hall
