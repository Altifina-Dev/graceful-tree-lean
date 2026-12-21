import Cut.ReverseBlock

/-!
Comparison of common rank blocks, including ties at a depth.
The initial segments count both sides. A lower bound on entries
strictly between two far depths rules out matching those depths.
-/

namespace Cut.Reverse

open ScaleHigh List

def rank (xs : List Slot) (t : ℤ) := (xs.filter (fun x => decide (x.depth ≤ t))).length

def Gap (xs ys : List Slot) (b : ℕ) (m : ℤ) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, x.depth + m < y.depth →
    rank xs x.depth + b ≤ rank ys (y.depth-1)

variable {xs ys us vs : List Slot} {m t : ℤ} {b : ℕ} {x y : Slot}

theorem rank_perm (e : xs.Perm ys) (t : ℤ) : rank xs t = rank ys t :=
  (e.filter _).length_eq

theorem rank_mono (h : m ≤ t) (xs : List Slot) : rank xs m ≤ rank xs t := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    unfold rank at *
    simp only [filter_cons,decide_eq_true_eq]
    split_ifs <;> (try simp only [length_cons]) <;> omega

theorem rank_append (xs ys : List Slot) (t : ℤ) :
    rank (xs ++ ys) t = rank xs t + rank ys t := by
  simp [rank]

theorem rank_pos (h : x ∈ xs) : 0 < rank xs x.depth := by
  have hm : x ∈ xs.filter (fun y => decide (y.depth ≤ x.depth)) := by simp [h]
  exact length_pos_of_mem hm

theorem Gap.perm (h : Gap xs ys b m) (e : us.Perm xs) (f : vs.Perm ys) :
    Gap us vs b m := by
  intro x hx y hy d
  rw [rank_perm e,rank_perm f]
  exact h _ (e.subset hx) _ (f.subset hy) d

theorem Ascending.past (o : Ascending xs) (hx : x ∈ xs.take b) (hy : y ∈ xs.drop b) :
    x.depth ≤ y.depth := by
  have split : Ascending (xs.take b ++ xs.drop b) := by rwa [take_append_drop]
  exact (pairwise_append.mp split).2.2 _ hx _ hy

theorem Ascending.after (o : Ascending xs) (hx : x ∈ xs.drop b) :
    rank xs x.depth = b + rank (xs.drop b) x.depth := by
  have all : rank (xs.take b) x.depth = b := by
    have le : b ≤ xs.length := by
      have := length_pos_of_mem hx
      rw [length_drop] at this
      omega
    unfold rank
    rw [filter_eq_self.mpr (fun _ hm => decide_eq_true (o.past hm hx)),length_take,
      Nat.min_eq_left le]
  calc
    _ = rank (xs.take b ++ xs.drop b) x.depth := by rw [take_append_drop]
    _ = _ := by rw [rank_append,all]

theorem rank_drop (xs : List Slot) (b : ℕ) (t : ℤ) :
    rank xs t ≤ b + rank (xs.drop b) t := by
  have le : rank (xs.take b) t ≤ b :=
    (length_filter_le _ _).trans (by rw [length_take]; exact Nat.min_le_left _ _)
  have := rank_append (xs.take b) (xs.drop b) t
  rw [take_append_drop] at this
  omega

theorem Ascending.before (o : Ascending ys) (hy : y ∈ ys.take b) :
    rank ys (y.depth-1) ≤ b := by
  have e : rank (ys.drop b) (y.depth-1) = 0 := by
    unfold rank
    rw [filter_eq_nil_iff.mpr]
    · rfl
    intro z hz
    have := o.past hy hz
    simp only [decide_eq_true_eq]
    omega
  have := rank_drop ys b (y.depth-1)
  omega

theorem Gap.next (h : Gap xs ys b m) (sx : Ascending xs) :
    Gap (xs.drop b) (ys.drop b) b m := by
  intro x hx y hy d
  have he := h x (mem_of_mem_drop hx) y (mem_of_mem_drop hy) d
  rw [sx.after hx] at he
  have := rank_drop ys b (y.depth-1)
  omega

theorem Gap.close (h : Gap xs ys b m) (sy : Ascending ys)
    (hx : x ∈ xs.take b) (hy : y ∈ ys.take b) : y.depth ≤ x.depth + m := by
  by_contra! d
  have := h x (mem_of_mem_take hx) y (mem_of_mem_take hy) d
  have := sy.before hy
  have := rank_pos (mem_of_mem_take hx)
  omega

#print axioms Gap.next
#print axioms Gap.close

end Cut.Reverse
