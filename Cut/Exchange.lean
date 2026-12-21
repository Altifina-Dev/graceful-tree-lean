import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-!
The twelve sums on three paths, Section 8 of the single-list construction.

The X and Y coordinates are on separate lists. An edge is stored as the
ordered pair (X coordinate, Y coordinate), even when traversed from Y to X.
The paths below include both the old marks and their new positions.
-/

namespace Cut.Exchange

open List

/-- An alternating walk from X to X. Each step appends two edges. -/
inductive Path where
  | stop (x : ℕ)
  | step (x y : ℕ) (rest : Path)
  deriving DecidableEq, Repr

namespace Path

def first : Path → ℕ
  | stop x | step x _ _ => x

def last : Path → ℕ
  | stop x => x
  | step _ _ p => p.last

def xs : Path → List ℕ
  | stop x => [x]
  | step x _ p => x :: p.xs

def ys : Path → List ℕ
  | stop _ => []
  | step _ y p => y :: p.ys

def edges : Path → List (ℕ × ℕ)
  | stop _ => []
  | step x y p => (x, y) :: (p.first, y) :: p.edges

def sums (p : Path) := p.edges.map (fun e => e.1 + e.2)

def rename (f g : ℕ → ℕ) : Path → Path
  | stop x => stop (f x)
  | step x y p => step (f x) (g y) (p.rename f g)

variable (f g : ℕ → ℕ) (p : Path)

@[simp] theorem first_rename : (p.rename f g).first = f p.first := by
  cases p <;> rfl

@[simp] theorem last_rename : (p.rename f g).last = f p.last := by
  induction p <;> simp [rename, last, *]

@[simp] theorem xs_rename : (p.rename f g).xs = p.xs.map f := by
  induction p <;> simp [rename, xs, *]

@[simp] theorem ys_rename : (p.rename f g).ys = p.ys.map g := by
  induction p <;> simp [rename, ys, *]

theorem edges_rename :
    (p.rename f g).edges = p.edges.map (fun e => (f e.1, g e.2)) := by
  induction p <;> simp [rename, edges, *]

@[simp] theorem length_rename : (p.rename f g).edges.length = p.edges.length := by
  rw [edges_rename, length_map]

end Path

inductive Choice where
  | keep
  | exchange
  | transfer
  deriving DecidableEq, Repr

/-- The three strings in each printed row, parsed two edges at a time. -/
def entry : Choice → Fin 3 → Path
  | .keep,     0 => .step 0 2 (.step 3 5 (.stop 6))
  | .keep,     1 => .step 1 0 (.step 4 3 (.stop 7))
  | .keep,     2 => .step 2 1 (.step 5 4 (.stop 8))
  | .exchange, 0 => .step 0 1 (.step 4 2 (.stop 7))
  | .exchange, 1 => .step 1 3 (.step 5 5 (.stop 6))
  | .exchange, 2 => .step 2 0 (.step 3 4 (.stop 8))
  | .transfer, 0 => .step 0 2 (.stop 7)
  | .transfer, 1 => .step 1 0 (.step 3 1 (.step 5 5 (.stop 6)))
  | .transfer, 2 => .step 2 3 (.step 4 4 (.stop 8))

def row (c : Choice) := [entry c 0, entry c 1, entry c 2]

def target (c : Choice) (i : Fin 3) : ℕ :=
  if c = .keep ∨ i = 2 then i.val else 1 - i.val

def gain (c : Choice) (i : Fin 3) : ℕ :=
  if c = .transfer then (if i = 0 then 2 else if i = 1 then 6 else 4) else 4

theorem entry_spec (c : Choice) : ∀ i : Fin 3,
    (entry c i).first = i.val ∧ (entry c i).last = 6 + target c i ∧
    (entry c i).edges.length = gain c i := by
  cases c <;> decide

theorem row_spec (c : Choice) :
    ((row c).flatMap Path.xs).Perm (range 9) ∧
    ((row c).flatMap Path.ys).Perm (range 6) ∧
    ((row c).flatMap Path.sums).Perm ((range 12).map Nat.succ) ∧
    ((row c).map Path.first).Perm (range 3) ∧
    ((row c).map Path.last).Perm ((range 3).map (6 + ·)) := by
  cases c <;> decide

theorem transfer_sums :
    (row .transfer).map Path.sums = [[2,9], [1,3,4,6,10,11], [5,7,8,12]] := by
  decide

/-- The odd block width is parameterized by its half-width a. -/
def width (a : ℕ) := 2 * a + 1

def shift (a t : ℕ) := (t + a) % width a

/-- Within a block of sums, the offset contributed by the cyclic shift. -/
def slot (a t : ℕ) := t + shift a t - a

theorem shift_eq {a t : ℕ} (ht : t < width a) :
    shift a t = if t ≤ a then t + a else t - a - 1 := by
  unfold shift width
  unfold width at ht
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem slot_eq {a t : ℕ} (ht : t < width a) :
    slot a t = if t ≤ a then 2 * t else 2 * t - width a := by
  rw [slot, shift_eq ht]
  unfold width at *
  split <;> omega

theorem shift_sum {a t : ℕ} (ht : t < width a) : t + shift a t = a + slot a t := by
  rw [slot, shift_eq ht]
  split <;> omega

private theorem perm_range_map {n : ℕ} {f : ℕ → ℕ}
    (bound : ∀ t, t < n → f t < n)
    (inj : ∀ s, s < n → ∀ t, t < n → f s = f t → s = t) :
    ((range n).map f).Perm (range n) := by
  apply Subperm.perm_of_length_le _ (by simp)
  apply subperm_of_subset
  · apply Nodup.map_on _ nodup_range
    simpa only [mem_range] using inj
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hx
    exact mem_range.mpr (bound t (mem_range.mp ht))

theorem shift_perm (a : ℕ) : ((range (width a)).map (shift a)).Perm (range (width a)) := by
  apply perm_range_map
  · intro t ht
    exact Nat.mod_lt _ (by unfold width; omega)
  · intro s hs t ht
    rw [shift_eq hs, shift_eq ht]
    unfold width at *
    split <;> split <;> omega

theorem slot_perm (a : ℕ) : ((range (width a)).map (slot a)).Perm (range (width a)) := by
  apply perm_range_map
  · intro t ht
    rw [slot_eq ht]
    unfold width at *
    split <;> omega
  · intro s hs t ht
    rw [slot_eq hs, slot_eq ht]
    unfold width at *
    split <;> split <;> omega

/-- Position u in block i of width v. -/
def pos (v u i : ℕ) := i * v + u

/-- Read the rectangle of positions in either order. -/
theorem blocks_perm (v m : ℕ) (u : ℕ → ℕ) (hu : ((range v).map u).Perm (range v)) :
    ((range v).flatMap (fun t => (range m).map (pos v (u t)))).Perm (range (m * v)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, range_add (n := m * v)]
    simp only [range_succ (n := m), map_append, map_singleton]
    refine (flatMap_append_perm _ _ _).symm.trans (ih.append ?_)
    rw [← map_eq_flatMap]
    simpa only [map_map, Function.comp_def, pos] using hu.map (m * v + ·)

/-- Replace block numbers by actual positions, with the cyclic shift on Y. -/
def expand (a t : ℕ) (p : Path) : Path :=
  p.rename (pos (width a) t) (pos (width a) (shift a t))

theorem expand_sums (a t : ℕ) (p : Path) :
    (expand a t p).sums = p.sums.map (pos (width a) (t + shift a t)) := by
  simp only [expand, Path.sums, Path.edges_rename, map_map, Function.comp_def]
  apply map_congr_left
  intro e _
  simp only [pos, Nat.add_mul]
  omega

def column (a t : ℕ) (c : Choice) := (row c).map (expand a t)

theorem column_spec {a t : ℕ} (ht : t < width a) (c : Choice) :
    ((column a t c).flatMap Path.xs).Perm ((range 9).map (pos (width a) t)) ∧
    ((column a t c).flatMap Path.ys).Perm ((range 6).map (pos (width a) (shift a t))) ∧
    ((column a t c).flatMap Path.sums).Perm
      ((range 12).map (fun i => width a + a + pos (width a) (slot a t) i)) ∧
    ((column a t c).map Path.first).Perm ((range 3).map (pos (width a) t)) ∧
    ((column a t c).map Path.last).Perm
      ((range 3).map (fun i => 6 * width a + pos (width a) t i)) := by
  obtain ⟨hx, hy, hs, hb, he⟩ := row_spec c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [column, flatMap_map, expand, Path.xs_rename, map_flatMap] using
      hx.map (pos (width a) t)
  · simpa only [column, flatMap_map, expand, Path.ys_rename, map_flatMap] using
      hy.map (pos (width a) (shift a t))
  · simp only [column, flatMap_map, expand_sums, ← map_flatMap]
    refine (hs.map _).trans (Perm.of_eq ?_)
    rw [map_map]
    apply map_congr_left
    intro i _
    simp only [Function.comp_def, pos, Nat.succ_mul, shift_sum ht]
    omega
  · simpa only [column, expand, map_map, Function.comp_def, Path.first_rename] using
      hb.map (pos (width a) t)
  · simp only [column, expand, map_map, Function.comp_def, Path.last_rename]
    have h := he.map (pos (width a) t)
    rw [map_map, map_map] at h
    refine h.trans (Perm.of_eq ?_)
    apply map_congr_left
    intro i _
    simp only [Function.comp_def, pos, Nat.add_mul]
    omega

private theorem assemble {a m b : ℕ} {u : ℕ → ℕ} {col : ℕ → List ℕ}
    (hu : ((range (width a)).map u).Perm (range (width a)))
    (hc : ∀ t, t < width a →
      (col t).Perm ((range m).map (fun i => b + pos (width a) (u t) i))) :
    ((range (width a)).flatMap col).Perm ((range (m * width a)).map (b + ·)) := by
  refine Perm.trans ?_ ((blocks_perm _ m u hu).map (b + ·))
  rw [map_flatMap]
  apply Perm.flatMap_left
  intro t ht
  rw [map_map]
  exact hc t (mem_range.mp ht)

private theorem assemble_zero {a m : ℕ} {u : ℕ → ℕ} {col : ℕ → List ℕ}
    (hu : ((range (width a)).map u).Perm (range (width a)))
    (hc : ∀ t, t < width a →
      (col t).Perm ((range m).map (pos (width a) (u t)))) :
    ((range (width a)).flatMap col).Perm (range (m * width a)) := by
  refine Perm.trans ?_ (blocks_perm _ m u hu)
  apply Perm.flatMap_left
  exact fun t ht => hc t (mem_range.mp ht)

/-- A list of paths realizes d passes on p marks. We record unshifted
sums starting at r, so there is no truncation of negative offsets. -/
structure Cover (p r d : ℕ) (ps : List Path) : Prop where
  starts : (ps.map Path.first).Perm (range p)
  ends : (ps.map Path.last).Perm ((range p).map (d * p + ·))
  xs : (ps.flatMap Path.xs).Perm (range ((d + 1) * p))
  ys : (ps.flatMap Path.ys).Perm (range (d * p))
  sums : (ps.flatMap Path.sums).Perm ((range (2 * d * p)).map (r + ·))

namespace Cover

variable {p r d : ℕ} {ps : List Path} (h : Cover p r d ps)
include h

theorem length : ps.length = p := by simpa using h.starts.length_eq

theorem rel_sums :
    ((ps.flatMap Path.sums).map (· - r)).Perm (range (2 * d * p)) := by
  simpa [Function.comp_def] using h.sums.map (· - r)

theorem simple_disjoint :
    (∀ q ∈ ps, q.xs.Nodup ∧ q.ys.Nodup ∧ q.sums.Nodup) ∧
    ps.Pairwise (fun q q' => q.xs.Disjoint q'.xs ∧ q.ys.Disjoint q'.ys ∧
      q.sums.Disjoint q'.sums) := by
  obtain ⟨hx, hx'⟩ := nodup_flatMap.mp (h.xs.symm.nodup nodup_range)
  obtain ⟨hy, hy'⟩ := nodup_flatMap.mp (h.ys.symm.nodup nodup_range)
  obtain ⟨hs, hs'⟩ := nodup_flatMap.mp
    (h.sums.symm.nodup (nodup_range.map (fun _ _ h' => Nat.add_left_cancel h')))
  refine ⟨fun q hq => ⟨hx q hq, hy q hq, hs q hq⟩, ?_⟩
  rw [pairwise_iff_get] at hx' hy' hs' ⊢
  exact fun i j hij => ⟨hx' i j hij, hy' i j hij, hs' i j hij⟩

end Cover

/-- All the printed rows may be chosen independently, one for each t. -/
def weave (a : ℕ) (pick : ℕ → Choice) :=
  (range (width a)).flatMap (fun t => column a t (pick t))

theorem weave_cover (a : ℕ) (pick : ℕ → Choice) :
    Cover (3 * width a) (width a + a) 2 (weave a pick) := by
  have hid : ((range (width a)).map id).Perm (range (width a)) := by simp
  have HC := fun t (ht : t < width a) => column_spec ht (pick t)
  constructor
  · rw [weave, map_flatMap]
    exact assemble_zero hid (fun t ht => (HC t ht).2.2.2.1)
  · rw [weave, map_flatMap, ← Nat.mul_assoc]
    exact assemble hid (fun t ht => (HC t ht).2.2.2.2)
  · rw [weave, flatMap_assoc, ← Nat.mul_assoc]
    exact assemble_zero hid (fun t ht => (HC t ht).1)
  · rw [weave, flatMap_assoc, ← Nat.mul_assoc]
    exact assemble_zero (shift_perm a) (fun t ht => (HC t ht).2.1)
  · rw [weave, flatMap_assoc, ← Nat.mul_assoc]
    exact assemble (slot_perm a) (fun t ht => (HC t ht).2.2.1)

theorem weave_entry {a t : ℕ} (pick : ℕ → Choice) (ht : t < width a) (i : Fin 3) :
    let q := expand a t (entry (pick t) i)
    q ∈ weave a pick ∧
    q.first = i.val * width a + t ∧
    q.last = (6 + target (pick t) i) * width a + t ∧
    q.edges.length = gain (pick t) i := by
  obtain ⟨hb, he, hl⟩ := entry_spec (pick t) i
  refine ⟨mem_flatMap.mpr ⟨t, mem_range.mpr ht, mem_map.mpr ⟨_, ?_, rfl⟩⟩, ?_⟩
  · have h : ∀ j : Fin 3, j ∈ ([0, 1, 2] : List (Fin 3)) := by decide
    exact (mem_map (f := entry (pick t)) (l := [0, 1, 2])).mpr ⟨i, h i, rfl⟩
  · simp only [expand, Path.first_rename, Path.last_rename, Path.length_rename, hb, he, hl,
      pos, and_self]

/-- The two passes in the coordinates of the statement, p = 3v and r = k - 1. -/
theorem twoPass {v : ℕ} (hv : v % 2 = 1) (pick : ℕ → Choice) :
    ∃ ps, Cover (3 * v) ((3 * v - 1) / 2) 2 ps ∧
      ∀ t, t < v → ∀ i : Fin 3, ∃ q ∈ ps,
        q.first = i.val * v + t ∧
        q.last = (6 + target (pick t) i) * v + t ∧
        q.edges.length = gain (pick t) i := by
  let a := (v - 1) / 2
  have hw : width a = v := by unfold width a; omega
  refine ⟨weave a pick, ?_, ?_⟩
  · have h := weave_cover a pick
    rw [hw, show v + a = (3 * v - 1) / 2 by unfold a; omega] at h
    exact h
  · intro t ht i
    have h := weave_entry (a := a) pick (hw.symm ▸ ht) i
    dsimp only at h
    rw [hw] at h
    exact ⟨_, h⟩

#print axioms twoPass
#print axioms weave_cover
#print axioms weave_entry
#print axioms Cover.simple_disjoint

end Cut.Exchange
