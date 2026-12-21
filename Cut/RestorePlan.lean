import Cut.RestoreColumns
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
The positions left after the signed placements have the same counts
on the two lists. A full depth has two ranks, a depleted one has one.
Costs count absolute depth differences and therefore bound each site's use.
-/

namespace Cut.Restore
open Finset

abbrev Profile := ℤ → Bool

def ranks (p : Profile) (D : Finset ℤ) :=
  D.biUnion fun j => if p j then ({2 * j, 2 * j + 1} : Finset ℤ) else {2 * j}

def depth (u : ℤ) := u / 2
def gap (u v : ℤ) := (depth u - depth v).natAbs

variable {p : Profile} {D E : Finset ℤ} {u j : ℤ} {c f : ℕ → ℕ}

theorem mem_ranks : u ∈ ranks p D ↔ depth u ∈ D ∧ (u % 2 = 0 ∨ p (depth u) = true) := by
  rw [ranks, mem_biUnion]
  constructor
  · rintro ⟨j, hj, hu⟩
    split at hu
    next h =>
      simp only [mem_insert, mem_singleton] at hu
      have e : depth u = j := by unfold depth; omega
      rw [e]
      exact ⟨hj, Or.inr h⟩
    next =>
      obtain rfl := mem_singleton.mp hu
      have e : depth (2 * j) = j := by unfold depth; omega
      rw [e]
      exact ⟨hj, Or.inl (by omega)⟩
  · rintro ⟨h, e⟩
    refine ⟨_, h, ?_⟩
    split
    · simp [depth]
      omega
    next hno =>
      have hzero := e.resolve_right hno
      rw [mem_singleton]
      unfold depth at *
      omega

theorem ranks_le (p : Profile) (D : Finset ℤ) : (ranks p D).card ≤ D.card * 2 := by
  apply card_biUnion_le_card_mul
  intro j _
  split
  · exact (card_insert_le _ _).trans (by simp)
  · simp

theorem ranks_union (p : Profile) (D E : Finset ℤ) : ranks p (D ∪ E) = ranks p D ∪ ranks p E := by
  ext i
  simp only [mem_ranks, mem_union, or_and_right]

/-- A permutation of ranks with admissible depth changes and a separate cost
bound at every absolute change. -/
def Plan (p : Profile) (D : Finset ℤ) (c : ℕ → ℕ) : Prop :=
  ∃ σ : ℤ → ℤ, Set.BijOn σ ↑(ranks p D) ↑(ranks p D) ∧
    (∀ i ∈ ranks p D, (depth i - depth (σ i)) % 4 = 0) ∧
    ∀ l, ((ranks p D).filter fun i => gap i (σ i) = l).card ≤ c l

namespace Plan

theorem mono (h : Plan p D c) (le : ∀ l, c l ≤ f l) : Plan p D f := by
  obtain ⟨σ, bij, md, cost⟩ := h
  exact ⟨σ, bij, md, fun l => (cost l).trans (le l)⟩

theorem union (a : Plan p D c) (b : Plan p E f) (dis : Disjoint D E) :
    Plan p (D ∪ E) (fun l => c l + f l) := by
  obtain ⟨σ, hσ, mσ, cσ⟩ := a
  obtain ⟨τ, hτ, mτ, cτ⟩ := b
  let g (i : ℤ) := if i ∈ ranks p D then σ i else τ i
  have gd (i : ℤ) (hi : i ∈ ranks p D) : g i = σ i := if_pos hi
  have ge (i : ℤ) (hi : i ∈ ranks p E) : g i = τ i :=
    if_neg fun h => disjoint_left.mp dis (mem_ranks.mp h).1 (mem_ranks.mp hi).1
  have hd : Set.BijOn g ↑(ranks p D) ↑(ranks p D) := hσ.congr fun i hi => (gd i hi).symm
  have he : Set.BijOn g ↑(ranks p E) ↑(ranks p E) := hτ.congr fun i hi => (ge i hi).symm
  have ne {i j : ℤ} (hi : i ∈ ranks p D) (hj : j ∈ ranks p E) : g i ≠ g j := by
    intro eq
    have hu := (mem_ranks.mp (hd.mapsTo hi)).1
    rw [eq] at hu
    exact disjoint_left.mp dis hu (mem_ranks.mp (he.mapsTo hj)).1
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [ranks_union, coe_union]
    apply hd.union he
    intro i hi j hj eq
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact hd.injOn hi hj eq
    · exact (ne hi hj eq).elim
    · exact (ne hj hi eq.symm).elim
    · exact he.injOn hi hj eq
  · intro i hi
    rw [ranks_union, mem_union] at hi
    rcases hi with hi | hi
    · rw [gd i hi]
      exact mσ i hi
    · rw [ge i hi]
      exact mτ i hi
  · intro l
    have cd : ((ranks p D).filter fun i => gap i (g i) = l) =
        ((ranks p D).filter fun i => gap i (σ i) = l) :=
      filter_congr fun i hi => by rw [gd i hi]
    have ce : ((ranks p E).filter fun i => gap i (g i) = l) =
        ((ranks p E).filter fun i => gap i (τ i) = l) :=
      filter_congr fun i hi => by rw [ge i hi]
    rw [ranks_union, filter_union, cd, ce]
    exact (card_union_le _ _).trans (Nat.add_le_add (cσ l) (cτ l))

theorem combine {α : Type*} (B : Finset α) (F : α → Finset ℤ) (cost : α → ℕ → ℕ)
    (dis : B.toSet.PairwiseDisjoint F) (each : ∀ b ∈ B, Plan p (F b) (cost b)) :
    Plan p (B.biUnion F) (fun l => ∑ b ∈ B, cost b l) := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨id, by simp [ranks], by simp [ranks], by simp [ranks]⟩
  | @insert b B hb ih =>
    have sub : (B : Set α) ⊆ ↑(insert b B : Finset α) := fun _ h => mem_insert_of_mem h
    have tail := ih (fun _ hx _ hy hne => dis (sub hx) (sub hy) hne)
      (fun x hx => each x (sub hx))
    have skip : Disjoint (F b) (B.biUnion F) := by
      rw [disjoint_biUnion_right]
      exact fun y hy => dis (mem_insert_self _ _) (sub hy) (fun e => hb (e.symm ▸ hy))
    rw [biUnion_insert]
    exact ((each b (mem_insert_self _ _)).union tail skip).mono fun l => by rw [sum_insert hb]

theorem bounded (σ : ℤ → ℤ) (bij : Set.BijOn σ ↑(ranks p D) ↑(ranks p D))
    (ok : ∀ i ∈ ranks p D, (depth i - depth (σ i)) % 4 = 0 ∧ (ranks p D).card ≤ c (gap i (σ i))) :
    Plan p D c := by
  refine ⟨σ, bij, fun i hi => (ok i hi).1, ?_⟩
  intro l
  by_cases h : ∃ i ∈ ranks p D, gap i (σ i) = l
  · obtain ⟨i, hi, rfl⟩ := h
    exact (card_filter_le _ _).trans (ok i hi).2
  · have h' : ((ranks p D).filter fun i => gap i (σ i) = l) = ∅ :=
      eq_empty_of_forall_notMem fun i hi => h ⟨i, mem_filter.mp hi⟩
    rw [h', card_empty]
    exact Nat.zero_le _

/-- Two full depths can be interchanged, on both sides at once. -/
theorem swap {x y : ℤ} (hx : p x = true) (hy : p y = true)
    (mod : (x - y) % 4 = 0) :
    Plan p {x, y} (fun l => if l = (x - y).natAbs then 4 else 0) := by
  let σ (i : ℤ) := 2 * (x + y) + 1 - i
  have hd (i : ℤ) : depth (σ i) = x + y - depth i := by unfold depth σ; omega
  have ok (i : ℤ) (hi : i ∈ ranks p {x, y}) : depth i = x ∨ depth i = y := by
    simpa using (mem_ranks.mp hi).1
  have hm (i : ℤ) (hi : i ∈ ranks p {x, y}) : σ i ∈ ranks p {x, y} := by
    rw [mem_ranks, hd]
    rcases ok i hi with e | e <;> simp [e, hx, hy]
  have inv (i : ℤ) : σ (σ i) = i := by unfold σ; omega
  apply bounded σ
  · exact ⟨fun i hi => hm i hi, (show Function.Involutive σ from inv).injective.injOn,
      fun i hi => ⟨_, hm i hi, inv i⟩⟩
  · intro i hi
    have hcard : ({x, y} : Finset ℤ).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    have hc : (ranks p {x, y}).card ≤ 4 := (ranks_le _ _).trans (Nat.mul_le_mul_right 2 hcard)
    unfold gap
    rw [hd]
    have := ok i hi
    split <;> omega

/-! A cyclic shift by two works for all eight count triples, including three singletons. -/

private theorem rotate (R : Finset ℤ) (hc : 3 ≤ (R.image depth).card) :
    ∃ σ : ℤ → ℤ, Set.BijOn σ ↑R ↑R ∧ ∀ i ∈ R, depth i ≠ depth (σ i) := by
  have size := hc.trans card_image_le
  let e := R.orderIsoOfFin rfl
  let rot (i : Fin R.card) : Fin R.card :=
    ⟨if i.val + 2 < R.card then i.val + 2 else i.val + 2 - R.card, by split <;> omega⟩
  have ri : Function.Injective rot := by
    intro i j h
    have := congrArg Fin.val h
    apply Fin.ext
    unfold rot at this
    dsimp at this
    split_ifs at this <;> omega
  have distinct (i : Fin R.card) : i ≠ rot i := by
    intro h
    have := congrArg Fin.val h
    unfold rot at this
    dsimp at this
    split at this <;> omega
  have stride (i j : Fin R.card) (h : i.val + 2 ≤ j.val) :
      (e i).val + 2 ≤ (e j).val := by
    let m : Fin R.card := ⟨i.val + 1, by omega⟩
    have lo : (e i).val < (e m).val := e.strictMono (show i < m from Nat.lt_succ_self _)
    have hi : (e m).val < (e j).val := e.strictMono (show m < j from h)
    omega
  let σ (x : ℤ) := if hx : x ∈ R then (e (rot (e.symm ⟨x, hx⟩))).val else x
  have eq (i : Fin R.card) : σ (e i).val = (e (rot i)).val := by
    unfold σ
    rw [dif_pos (e i).property]
    change (e (rot (e.symm (e i)))).val = _
    rw [e.symm_apply_apply]
  have repr (x : ℤ) (hx : x ∈ R) : ∃ i, (e i).val = x :=
    ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  refine ⟨σ, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := repr x hx
    rw [eq]
    exact (e _).property
  · intro x hx y hy he
    obtain ⟨i, rfl⟩ := repr x hx
    obtain ⟨j, rfl⟩ := repr y hy
    rw [eq, eq] at he
    exact congrArg (fun k => (e k).val) (ri (e.injective (Subtype.ext he)))
  · intro x hx
    obtain ⟨i, rfl⟩ := repr x hx
    obtain ⟨j, rfl⟩ := Finite.surjective_of_injective ri i
    exact ⟨(e j).val, (e j).property, eq j⟩
  · intro x hx he
    obtain ⟨i, rfl⟩ := repr x hx
    rw [eq] at he
    by_cases small : R.card = 3
    · have inj := injOn_of_card_image_eq (f := depth) (s := R)
        (le_antisymm card_image_le (small.le.trans hc))
      exact distinct i (e.injective (Subtype.ext (inj (e i).property (e (rot i)).property he)))
    have move : i.val + 2 ≤ (rot i).val ∨ (rot i).val + 2 ≤ i.val := by
      unfold rot
      dsimp
      split <;> omega
    unfold depth at he
    rcases move with h | h
    · have := stride i (rot i) h
      omega
    · have := stride (rot i) i h
      omega

def groupFee (v : ℤ) (l : ℕ) := if (l : ℤ) = 4 * v ∨ (l : ℤ) = 8 * v then 6 else 0

theorem three (p : Profile) (d : ℤ → ℤ) (b : ℤ) (pos : 0 < d b) :
    Plan p (triple d b) (groupFee (d b)) := by
  let R := ranks p (triple d b)
  have hc : (triple d b).card = 3 := by
    unfold triple
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp <;> omega
  have sub : triple d b ⊆ R.image depth := by
    intro j hj
    have eq : depth (2 * j) = j := by unfold depth; omega
    exact mem_image.mpr ⟨2 * j, mem_ranks.mpr ⟨eq.symm ▸ hj, Or.inl (by omega)⟩, eq⟩
  obtain ⟨σ, bij, skip⟩ := rotate R (hc.symm.le.trans (card_le_card sub))
  apply bounded σ bij
  intro i hi
  have h₁ := (mem_ranks.mp hi).1
  have h₂ := (mem_ranks.mp (bij.mapsTo hi)).1
  have h₃ := skip i hi
  have hr := ranks_le p (triple d b)
  simp only [triple, mem_insert, mem_singleton] at h₁ h₂
  unfold groupFee gap
  split <;> omega

end Plan

#print axioms Plan.three

end Cut.Restore
