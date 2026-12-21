import Cut.PathsSchedule
import Mathlib.Data.Finset.Max

/-!
Derive ordering errors and local omission bounds from the ranges of the
actual lists. The first matching may have larger errors on two short
blocks at its ends. Their elements do not need to be sorted in advance.
-/

namespace Cut.Opening
open List Exchange

/-- All entries are in [u−e,u+length+e). The lower endpoint is truncated
at zero. A simple list in this interval misses at most 2e integers. -/
def Block (u e : ℕ) (xs : List ℕ) :=
  ∀ i ∈ xs, u ≤ i+e ∧ i < u+xs.length+e

theorem Block.holes {u e : ℕ} {xs : List ℕ} (h : Block u e xs)
    (hd : xs.Nodup) {a b : ℕ} (lo : u ≤ a) (hi : b < u+xs.length) :
    Opening.holes xs a b ≤ 2*e := by
  let I := Finset.Icc (u-e) (u+xs.length+e-1)
  have sub : xs.toFinset ⊆ I := by
    intro i hi
    have := h i (mem_toFinset.mp hi)
    rw [Finset.mem_Icc]
    omega
  have sub' : Finset.Icc a b \ xs.toFinset ⊆ I \ xs.toFinset := by
    intro i hit
    obtain ⟨hl,hn⟩ := Finset.mem_sdiff.mp hit
    rw [Finset.mem_Icc] at hl
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hn⟩
  have k := Finset.card_le_card sub'
  rw [Finset.card_sdiff_of_subset sub, toFinset_card_of_nodup hd] at k
  unfold I at k
  rw [Nat.card_Icc] at k
  unfold Opening.holes
  omega

/-- A rank-by-rank error bound only needs the containing interval and
distinctness. Take the smallest available rank at each step. -/
theorem Block.order {u e : ℕ} {xs : List ℕ} (h : Block u e xs) (hd : xs.Nodup) :
    ∃ ys, xs.Perm ys ∧ error u ys ≤ xs.length*e := by
  induction hn : xs.length using Nat.strong_induction_on generalizing u xs with
  | h n ih =>
    by_cases hz : xs = []
    · subst xs
      exact ⟨[],Perm.refl _,by simp [error]⟩
    have ne : xs.toFinset.Nonempty := by
      obtain ⟨x,hx⟩ := exists_mem_of_ne_nil _ hz
      exact ⟨x,mem_toFinset.mpr hx⟩
    let x := xs.toFinset.min' ne
    have hx : x ∈ xs := mem_toFinset.mp (Finset.min'_mem _ _)
    have least (i : ℕ) (hi : i ∈ xs) : x ≤ i :=
      Finset.min'_le _ _ (mem_toFinset.mpr hi)
    have sub : xs.toFinset ⊆ Finset.Icc x (u+xs.length+e-1) := by
      intro i hi
      have hi' := mem_toFinset.mp hi
      have := h _ hi'
      exact Finset.mem_Icc.mpr ⟨least i hi',by omega⟩
    have k := Finset.card_le_card sub
    rw [Nat.card_Icc,toFinset_card_of_nodup hd] at k
    have perm := perm_cons_erase hx
    have len := perm.length_eq
    rw [length_cons] at len
    obtain ⟨no,hd'⟩ := nodup_cons.mp (perm.nodup hd)
    have hx' := h _ hx
    have bound : Block (u+1) e (xs.erase x) := by
      intro i hi
      have hi' := mem_of_mem_erase hi
      have ne : i ≠ x := fun eq => no (eq ▸ hi)
      have := least i hi'
      have := h _ hi'
      omega
    obtain ⟨ys,hp,he⟩ := ih (xs.erase x).length (by omega) bound hd' rfl
    refine ⟨x :: ys,perm.trans (hp.cons x),?_⟩
    rw [error,← hn,len,Nat.succ_mul]
    omega

theorem error_append (u : ℕ) (xs ys : List ℕ) :
    error u (xs ++ ys) = error u xs + error (u+xs.length) ys := by
  induction xs generalizing u with
  | nil => simp [error]
  | cons i xs ih =>
    rw [cons_append,error,error,ih,length_cons,
      show u+1+xs.length = u+(xs.length+1) by omega]
    omega

theorem Block.candidates {u e t r : ℕ} {xs : List ℕ} (h : Block u e xs)
    (hd : xs.Nodup) (lo : u ≤ t+3*r) (hi : t+5*r < u+xs.length) :
    2*r+1 ≤ (xs.filter (inBand t r)).length + 2*e := by
  have sub : Finset.Icc (t+3*r) (t+5*r) ⊆ (xs.filter (inBand t r)).toFinset ∪
      (Finset.Icc (t+3*r) (t+5*r) \ xs.toFinset) := by
    intro i hi'
    rw [Finset.mem_union,mem_toFinset,mem_filter,Finset.mem_sdiff]
    by_cases him : i ∈ xs
    · exact .inl ⟨him,decide_eq_true (Finset.mem_Icc.mp hi')⟩
    · exact .inr ⟨hi',by simpa using him⟩
  have hb := (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (toFinset_card_le _) (h.holes hd lo hi)))
  rw [Nat.card_Icc] at hb
  omega

theorem Block.join {u e : ℕ} {xs ys : List ℕ}
    (h : Block u e xs) (k : Block (u+xs.length) e ys) : Block u e (xs ++ ys) := by
  intro i hi
  rw [length_append]
  rcases mem_append.mp hi with hi | hi
  · have := h i hi
    omega
  · have := k i hi
    omega

theorem Block.relax {u e e' : ℕ} {xs : List ℕ}
    (h : Block u e xs) (he : e ≤ e') : Block u e' xs := by
  intro i hi
  have := h i hi
  omega

theorem Block.perm {u e : ℕ} {xs ys : List ℕ}
    (h : Block u e xs) (hp : xs.Perm ys) : Block u e ys := by
  intro i hi
  rw [← hp.length_eq]
  exact h i (hp.symm.subset hi)

theorem Block.near {u e N c : ℕ} {xs : List ℕ} (h : Block u e xs)
    (lo : c+e ≤ u+N) (hi : u+xs.length+e ≤ c+N+1) : Near N c xs := by
  intro i hi'
  have := h _ hi'
  omega

/-- Only the moved marks and the part near the overlap need the larger
tolerance. The middle block may be listed in any order. -/
theorem first_error {u e E : ℕ} {first moved core tail : List ℕ}
    (h : first.Perm (moved ++ core ++ tail)) (hd : first.Nodup)
    (a : Block u E moved) (b : Block (u+moved.length) e core)
    (c : Block (u+(moved ++ core).length) E tail) :
    ∃ ys, first.Perm ys ∧
      error u ys ≤ moved.length*E + core.length*e + tail.length*E := by
  have k := h.nodup hd
  obtain ⟨xs,hx,ex⟩ := a.order k.of_append_left.of_append_left
  obtain ⟨ys,hy,ey⟩ := b.order k.of_append_left.of_append_right
  obtain ⟨zs,hz,ez⟩ := c.order k.of_append_right
  refine ⟨xs ++ ys ++ zs,h.trans ((hx.append hy).append hz),?_⟩
  rw [error_append, error_append, ← (hx.append hy).length_eq, ← hx.length_eq]
  omega

/-- The deletion bands all fit inside the two halves, even at their
printed extreme offsets. -/
theorem band_fits {w q : ℕ} (he : 20*q ≤ w) (hl : 300 ≤ Nat.sqrt (w*q)) :
    7*Nat.sqrt (w*q) < 2*w+q := by
  have h := Nat.sqrt_le (w*q)
  have he' := Nat.mul_le_mul_left w he
  rw [Nat.mul_left_comm w 20] at he'
  apply Nat.mul_self_lt_mul_self_iff.mp
  nlinarith only [h,he',hl,Nat.zero_le q,Nat.zero_le w]

#print axioms first_error
#print axioms band_fits
#print axioms Block.order
#print axioms Block.candidates

end Cut.Opening
