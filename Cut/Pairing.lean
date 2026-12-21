import Cut.Depth

/-! Pairing successive vertices after the center. Work on both sides of
the cut so that no convention on the side of the center is needed. -/

namespace Cut.Spider
open List

def side (a : ℕ) (b : Bool) (x : ℕ) := decide (x < a) == b

def pairs (as : Arms) := (as.map fun xs => xs.length / 2).sum

def missed (as : Arms) (c a : ℕ) := ((links c as).filter (same a)).length

theorem pair_count (a : ℕ) (b : Bool) (xs : List ℕ) (c : ℕ) :
    xs.length / 2 ≤ (xs.filter (side a b)).length +
      ((chain c xs).filter (same a)).length := by
  match xs with
  | [] => simp
  | [_] => simp
  | u :: v :: vs =>
    have h := pair_count a b vs v
    have H : side a b u = true ∨ side a b v = true ∨ same a (u,v) = true := by
      by_cases hu : u < a <;> by_cases hv : v < a <;> cases b <;> simp [same,side,hu,hv]
    simp only [length_cons,chain,filter_cons]
    rcases H with H | H | H <;> simp only [H,if_true,length_cons] <;>
      split_ifs <;> (try simp only [length_cons]) <;> omega
termination_by xs.length

theorem all_pairs (as : Arms) (c a : ℕ) (b : Bool) :
    pairs as ≤ (as.flatten.filter (side a b)).length + missed as c a := by
  unfold missed links pairs
  induction as with
  | nil => simp
  | cons xs as ih =>
    rw [map_cons,sum_cons,flatten_cons,flatMap_cons,filter_append,filter_append,
      length_append,length_append]
    have := pair_count a b xs c
    omega

theorem many (a n : ℕ) (b : Bool) (ha : a ≤ n) :
    ((range n).filter (side a b)).length = if b then a else n-a := by
  induction n,ha using Nat.le_induction with
  | base =>
    have ht (x : ℕ) (hx : x ∈ range a) : side a b x = b := by
      rw [side,decide_eq_true (mem_range.mp hx)]
      cases b <;> rfl
    cases b
    · have h : (range a).filter (side a false) = [] :=
        filter_eq_nil_iff.mpr (fun x hx => by simp [ht x hx])
      simp [h]
    · have h : (range a).filter (side a true) = range a :=
        filter_eq_self.mpr ht
      simp [h]
  | succ n hn ih =>
    rw [range_succ,filter_append,length_append,ih]
    cases b <;> simp [side, Nat.not_lt_of_le hn]
    omega

/-- A labeled spider, stated using the lists read along the arms.
The center is counted once and each edge occurs once. -/
structure Labeled (as : Arms) (c N : ℕ) : Prop where
  vertices : (c :: as.flatten).Perm (range (N+1))
  edges : ((links c as).map length).Perm (colors N)

def fromCut (c a n : ℕ) := if c < a then min (a-1-c) (n-a) else min (c-a) a

theorem reach {as : Arms} {c N a : ℕ} (h : Labeled as c N) (ha : a ≤ N) :
    pairs as ≤ min c (N-c) + fromCut c a (N+1) + missed as c a := by
  have hc : c < N+1 := mem_range.mp (h.vertices.mem_iff.mp (mem_cons_self ..))
  have hl := (h.vertices.filter (side a true)).length_eq
  have hr := (h.vertices.filter (side a false)).length_eq
  rw [many _ _ _ (by omega),filter_cons] at hl hr
  have h₁ := all_pairs as c a true
  have h₂ := all_pairs as c a false
  by_cases hh : c < a
  · have H : side a true c = true := by simp [side,hh]
    have H' : side a false c = false := by simp [side,hh]
    rw [H] at hl
    rw [H'] at hr
    simp only [Bool.false_eq_true,if_true,if_false,length_cons] at hl hr
    unfold fromCut
    simp only [hh,if_true,min_def]
    split_ifs <;> omega
  · have H : side a true c = false := by simp [side,hh]
    have H' : side a false c = true := by simp [side,hh]
    rw [H] at hl
    rw [H'] at hr
    simp only [Bool.false_eq_true,if_true,if_false,length_cons] at hl hr
    unfold fromCut
    simp only [hh,if_false,min_def]
    split_ifs <;> omega

end Cut.Spider

#print axioms Cut.Spider.reach
