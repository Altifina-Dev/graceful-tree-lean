import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
The donor walk in Section 12. Peel off a column and a row together.
One square uses the first column and first row, and another uses the next
column and first row. The passage to the next diagonal point and back
connects the squares, so the construction builds a tour directly.
-/

namespace Cut.Hall.Walk
open Finset

abbrev Counts := (ℤ → ℤ) × (ℤ → ℤ)

def col (x n : ℤ) : Counts := (fun i => if i = x then n else 0, 0)
def row (y n : ℤ) : Counts := (0, fun i => if i = y then n else 0)

/-- Vertical steps charge the column, horizontal steps the row. -/
inductive Path : ℤ → ℤ → ℤ → ℤ → Counts → Prop where
  | stay (x y : ℤ) : Path x y x y 0
  | up (x y : ℤ) : Path x y x (y + 1) (col x 1)
  | down (x y : ℤ) : Path x (y + 1) x y (col x 1)
  | right (x y : ℤ) : Path x y (x + 1) y (row y 1)
  | left (x y : ℤ) : Path (x + 1) y x y (row y 1)
  | join {x y u v s t : ℤ} {c d : Counts} :
      Path x y u v c → Path u v s t d → Path x y s t (c + d)

variable {x y z l h a b s t : ℤ} {C F : Counts}

private lemma col_add (i a b : ℤ) : col i (a + b) = col i a + col i b := by
  ext j <;> simp [col]
  split <;> simp

private lemma row_add (i a b : ℤ) : row i (a + b) = row i a + row i b := by
  ext j <;> simp [row]
  split <;> simp

private lemma col_zero (i : ℤ) : col i 0 = 0 := by ext j <;> simp [col]
private lemma row_zero (i : ℤ) : row i 0 = 0 := by ext j <;> simp [row]

private lemma column_pairs (x y : ℤ) (ha : 0 ≤ a) : Path x y x y (col x (2 * a)) := by
  induction a, ha using Int.le_induction with
  | base => simpa only [mul_zero, col_zero] using Path.stay x y
  | succ a _ ih =>
    rw [show 2 * (a + 1) = 2 * a + 1 + 1 by omega, col_add, col_add]
    exact (ih.join (.up x y)).join (.down x y)

private lemma row_pairs (x y : ℤ) (hb : 0 ≤ b) : Path x y x y (row y (2 * b)) := by
  induction b, hb using Int.le_induction with
  | base => simpa only [mul_zero, row_zero] using Path.stay x y
  | succ b _ ih =>
    rw [show 2 * (b + 1) = 2 * b + 1 + 1 by omega, row_add, row_add]
    exact (ih.join (.right x y)).join (.left x y)

private def square (x y s : ℤ) := col x s + row (y + 1) s + col (x + 1) s + row y s

private lemma unit_square (x y : ℤ) (hs : s = 0 ∨ s = 1) : Path x y x y (square x y s) := by
  rcases hs with rfl | rfl
  · simpa only [square, col_zero, row_zero, add_zero] using Path.stay x y
  · exact (((Path.up x y).join (.right x (y + 1))).join (.down (x + 1) y)).join (.left x y)

/-- Parameters `s,t` indicate the two squares, `a,b` count doubled edges.
The remaining two doubled steps form the diagonal connection. -/
def spent (l a b s t : ℤ) : Counts :=
  col l (2 * a + s) + col (l + 1) (s + t + 2) + col (l + 2) t +
  row l (2 * b + s + t + 2) + row (l + 1) (s + t)

private lemma link (l : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : s = 0 ∨ s = 1) (ht : t = 0 ∨ t = 1) :
    ∃ U V, Path l l (l + 1) (l + 1) U ∧ Path (l + 1) (l + 1) l l V ∧
      U + V = spent l a b s t := by
  have U := (((((column_pairs l l ha).join (row_pairs l l hb)).join
    (unit_square l l hs)).join (.right l l)).join (unit_square (l + 1) l ht)).join (.up (l + 1) l)
  have V := (Path.down (l + 1) l).join (.left l l)
  refine ⟨_, _, U, V, ?_⟩
  have hc : col (l + 1) 2 = col (l + 1) 1 + col (l + 1) 1 := (col_add _ 1 1)
  have hr : row l 2 = row l 1 + row l 1 := (row_add _ 1 1)
  simp only [square, spent, col_add, row_add, hc, hr, show l + 1 + 1 = l + 2 by omega]
  abel

/-- Decomposition at a diagonal point. Rotating there will give the required start. -/
def Through (l z : ℤ) (C : Counts) : Prop :=
  ∃ U V, Path l l z z U ∧ Path z z l l V ∧ U + V = C

theorem Through.rotate (h : Through l z C) : Path z z z z C := by
  obtain ⟨U, V, hU, hV, rfl⟩ := h
  rw [add_comm]
  exact hV.join hU

private lemma Through.extend (h : Through (l + 1) z (C - F))
    (linking : ∃ U V, Path l l (l + 1) (l + 1) U ∧ Path (l + 1) (l + 1) l l V ∧ U + V = F) :
    Through l z C := by
  obtain ⟨U, V, hU, hV, hF⟩ := linking
  obtain ⟨W, X, hW, hX, hC⟩ := h
  refine ⟨_, _, hU.join hW, hX.join hV, ?_⟩
  calc
    _ = (W + X) + (U + V) := by abel
    _ = C := by rw [hC, hF, sub_add_cancel]

private lemma Through.start (h : Through l z C) : Through l l C := by
  obtain ⟨U, V, hU, hV, rfl⟩ := h
  exact ⟨_, _, hU.join hV, Path.stay _ _, add_zero _⟩

/-- Parities in one residue class, with the offset sum taken over all leaves. -/
structure Parity (I : Finset ℤ) (C : Counts) : Prop where
  vertical : (2 : ℤ) ∣ ∑ i ∈ I, C.1 i
  horizontal : (2 : ℤ) ∣ ∑ i ∈ I, C.2 i
  moment : (2 : ℤ) ∣ ∑ i ∈ I, i * (C.1 i + C.2 i)

variable {I : Finset ℤ}

theorem Parity.sub (hc : Parity I C) (hf : Parity I F) : Parity I (C - F) := by
  constructor
  · simpa only [Prod.fst_sub, Pi.sub_apply, sum_sub_distrib] using
      dvd_sub hc.vertical hf.vertical
  · simpa only [Prod.snd_sub, Pi.sub_apply, sum_sub_distrib] using
      dvd_sub hc.horizontal hf.horizontal
  · have eq (i : ℤ) : i * ((C - F).1 i + (C - F).2 i) =
        i * (C.1 i + C.2 i) - i * (F.1 i + F.2 i) := by
      change i * ((C.1 i - F.1 i) + (C.2 i - F.2 i)) = _
      ring
    simp only [eq, sum_sub_distrib]
    exact dvd_sub hc.moment hf.moment

private lemma spent_parity (a b s : ℤ) (hl : l ∈ I) (hn : l + 1 ∈ I)
    (ht : l + 2 ∈ I ∨ t = 0) : Parity I (spent l a b s t) := by
  have ht' : (if l + 2 ∈ I then t else 0) = t := by rcases ht with e | e <;> simp [e]
  have hw : (if l + 2 ∈ I then (l + 2) * t else 0) = (l + 2) * t := by
    rcases ht with e | e <;> simp [e]
  constructor
  · simp only [spent, col, row, Prod.fst_add, Pi.add_apply, Pi.zero_apply, add_zero,
      sum_add_distrib, sum_ite_eq', if_pos hl, if_pos hn, ht']
    omega
  · simp only [spent, col, row, Prod.snd_add, Pi.add_apply, zero_add,
      sum_add_distrib, sum_ite_eq', if_pos hl, if_pos hn]
    omega
  · simp only [spent, col, row, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply,
      zero_add, add_zero, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq',
      if_pos hl, if_pos hn, hw]
    exact ⟨l * (a + b) + (2 * l + 1) * s + (2 * l + 2) * t + 2 * l + 1, by ring⟩

/-- The first two columns may already have paid for earlier squares. -/
private structure Stock (l h : ℤ) (C : Counts) : Prop where
  outside : ∀ i, i < l ∨ h < i → C.1 i = 0 ∧ C.2 i = 0
  inside : ∀ i, l ≤ i → i ≤ h →
    (if i = l then 4 else if i = l + 1 then 8 else 9) ≤ C.1 i ∧
    (if i = l then 4 else 6) ≤ C.2 i

private lemma next_stock (c : Stock l h C)
    (hs : s = 0 ∨ s = 1) (ht : t = 0 ∨ t = 1) (fit : l + 2 ≤ h ∨ t = 0)
    (hl : l + 1 ≤ h) (ea : 2 * a + s = C.1 l) (eb : 2 * b + s + t + 2 = C.2 l) :
    Stock (l + 1) h (C - spent l a b s t) := by
  have f (i : ℤ) : (C - spent l a b s t).1 i = C.1 i -
      ((if i = l then 2 * a + s else 0) + (if i = l + 1 then s + t + 2 else 0) +
       (if i = l + 2 then t else 0)) := by simp [spent, col, row]
  have g (i : ℤ) : (C - spent l a b s t).2 i = C.2 i -
      ((if i = l then 2 * b + s + t + 2 else 0) + (if i = l + 1 then s + t else 0)) := by
    simp [spent, col, row]
  constructor
  · intro i hi
    rw [f, g]
    by_cases e : i = l
    · subst i
      simp [ea, eb]
    have := c.outside i (by omega)
    split_ifs <;> omega
  · intro i hi hi'
    have hp := c.inside i (by omega) hi'
    rw [f, g]
    split_ifs at hp ⊢ <;> omega

private lemma sum_two (hl : l ∈ I) (hn : l + 1 ∈ I) (f : ℤ → ℤ)
    (hz : ∀ i, i < l ∨ l + 1 < i → f i = 0) :
    (∑ i ∈ I, f i) = f l + f (l + 1) := by
  have sub : ({l, l + 1} : Finset ℤ) ⊆ I := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hl
    · exact hn
  rw [← sum_subset sub (fun i _ hi => hz i (by simp at hi; omega))]
  simp

/-- In the final two columns the second square would leave the interval.
The offset parity forces its coefficient to vanish. -/
private lemma last_two (hl : l ∈ I) (hn : l + 1 ∈ I)
    (c : Stock l (l + 1) C) (par : Parity I C) : (2 : ℤ) ∣ C.1 l + C.2 l := by
  obtain ⟨u, hu⟩ := par.vertical
  obtain ⟨v, hv⟩ := par.horizontal
  obtain ⟨w, hw⟩ := par.moment
  rw [sum_two hl hn _ (fun i hi => (c.outside i hi).1)] at hu
  rw [sum_two hl hn _ (fun i hi => (c.outside i hi).2)] at hv
  rw [sum_two hl hn _ (by
    intro i hi
    rw [(c.outside i hi).1, (c.outside i hi).2, zero_add, mul_zero])] at hw
  refine ⟨(l + 1) * (u + v) - w, ?_⟩
  calc
    _ = (l + 1) * ((C.1 l + C.1 (l + 1)) + (C.2 l + C.2 (l + 1))) -
      (l * (C.1 l + C.2 l) + (l + 1) * (C.1 (l + 1) + C.2 (l + 1))) := by ring
    _ = _ := by rw [hu, hv, hw]; ring

private lemma single (hl : l ∈ I) (c : Stock l l C) (par : Parity I C) : Through l l C := by
  obtain ⟨u, hu⟩ := par.vertical
  obtain ⟨v, hv⟩ := par.horizontal
  rw [sum_eq_single_of_mem l hl (fun i _ hi => (c.outside i (by omega)).1)] at hu
  rw [sum_eq_single_of_mem l hl (fun i _ hi => (c.outside i (by omega)).2)] at hv
  have h := c.inside l le_rfl le_rfl
  simp at h
  refine ⟨_, _, column_pairs l l (show 0 ≤ u by omega), row_pairs l l (show 0 ≤ v by omega), ?_⟩
  ext i
  · by_cases hi : i = l
    · simp [col, row, hi, hu]
    · simp [col, row, hi, (c.outside i (by omega)).1]
  · by_cases hi : i = l
    · simp [col, row, hi, hv]
    · simp [col, row, hi, (c.outside i (by omega)).2]

private theorem through_interval (hz : l ≤ z) (hz' : z ≤ h)
    (inside : ∀ i, l ≤ i → i ≤ h → i ∈ I)
    (c : Stock l h C) (par : Parity I C) : Through l z C := by
  generalize he : (h - l).toNat = n
  induction n generalizing l z C with
  | zero =>
    have eh : h = l := by omega
    have ez : z = l := by omega
    subst h z
    exact single (inside _ le_rfl le_rfl) c par
  | succ n ih =>
    have hl : l + 1 ≤ h := by omega
    have hlI := inside l le_rfl (by omega)
    have hnI := inside (l + 1) (by omega) hl
    have supply := c.inside l le_rfl (by omega)
    simp at supply
    let s := C.1 l % 2
    let t := (C.2 l - s) % 2
    let a := C.1 l / 2
    let b := (C.2 l - s) / 2 - 1
    have hs : s = 0 ∨ s = 1 := by unfold s; omega
    have ht : t = 0 ∨ t = 1 := by unfold t; omega
    have ha : 0 ≤ a := by unfold a; omega
    have hb : 0 ≤ b := by unfold b; omega
    have ea : 2 * a + s = C.1 l := by unfold a s; omega
    have eb : 2 * b + s + t + 2 = C.2 l := by unfold b t; omega
    have fit : l + 2 ≤ h ∨ t = 0 := by
      by_cases hh : h = l + 1
      · subst h
        have := last_two hlI hnI c par
        omega
      · omega
    have nextC := next_stock c hs ht fit hl ea eb
    have nextP := par.sub (spent_parity a b s hlI hnI (fit.imp_left (inside _ (by omega))))
    have tail (w : ℤ) (hw : l + 1 ≤ w) (hw' : w ≤ h) :
        Through l w C := by
      have tailPath := ih hw hw' (fun i hi => inside i (by omega)) nextC nextP (by omega)
      exact tailPath.extend (link l ha hb hs ht)
    by_cases eq : z = l
    · subst z
      exact (tail _ le_rfl hl).start
    exact tail z (by omega) hz'

/-- Ten steps at every offset, the two even side totals and an even weighted sum
suffice for a closed walk starting at any prescribed diagonal point. -/
theorem donor_square (hz : l ≤ z) (hz' : z ≤ h)
    (outside : ∀ i, i < l ∨ h < i → C.1 i = 0 ∧ C.2 i = 0)
    (supply : ∀ i, l ≤ i → i ≤ h → 10 ≤ C.1 i ∧ 10 ≤ C.2 i)
    (par : Parity (Icc l h) C) : Path z z z z C := by
  apply Through.rotate (l := l)
  refine through_interval hz hz' (fun i hi hi' => mem_Icc.mpr ⟨hi, hi'⟩)
    ⟨outside, ?_⟩ par
  intro i hi hi'
  have := supply i hi hi'
  split_ifs <;> omega

#print axioms donor_square

end Cut.Hall.Walk
