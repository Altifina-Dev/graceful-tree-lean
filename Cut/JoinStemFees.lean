import Cut.JoinStemTrace

/-!
For a joined run the final sum is charged once. Its terminal vertex
was already included in the reserved positions.
-/

namespace Cut.Join.Grid.Ticket

open Finset Run

variable (a : Ticket) {ι : Type*}

def fee (s : Bool) (f : ι → Run) (r : Ranks ι) (i : ι) :=
  a.through s (fun t => r (i,t)) (f i).n +
    if (f i).joined then a.sumAt s (sumRank r (i,(f i).n+1)) else 0

def allowance [DecidableEq ι] (s : Bool) (A : Finset ι) (f : ι → Run) (r : Ranks ι) (i : ι) :=
  if i ∈ A then a.fee s f r i else 0

theorem unjoined {s : Bool} {A : Finset ι} [DecidableEq ι] {f : ι → Run} (r : Ranks ι)
    {i : ι} (hi : i ∈ A) (hn : (f i).joined = false) :
    a.through s (fun t => r (i,t)) (f i).n = a.allowance s A f r i := by
  simp [allowance,hi,fee,hn]

theorem joined {s : Bool} {A : Finset ι} [DecidableEq ι] {f : ι → Run} (r : Ranks ι)
    {i : ι} (hi : i ∈ A) (hn : (f i).joined = true) :
    a.through s (fun t => r (i,t)) ((f i).n+1) =
      a.allowance s A f r i + a.node s (r (i,(f i).n+1)) := by
  simp [allowance,hi,fee,hn,through,Finset.sum_range_succ,sumRank,Nat.add_assoc]

theorem off (s : Bool) (hs : s ≠ a.side) (A : Finset ι) [DecidableEq ι]
    (f : ι → Run) (r : Ranks ι) (i : ι) : a.allowance s A f r i = 0 := by
  simp [allowance,fee,through,sumAt,node,atRank,hs]

private theorem shift (n : ℕ) (f : ℕ → ℕ) :
    ∑ t ∈ Icc 1 n, f t = ∑ t ∈ range n, f (t+1) := by
  symm
  apply sum_bij' (fun t _ => t+1) (fun t _ => t-1)
  all_goals simp [mem_Icc,mem_range] <;> intros <;> omega

theorem fees (A : Finset ι) [DecidableEq ι] (f : ι → Run) (r : Ranks ι) :
    ∑ i ∈ A, a.fee a.side f r i = (Run.added A f r a.bill).count a.index := by
  rw [← a.count]
  cases hb : a.bill
  · simp only [Run.added,Bool.false_eq_true,if_false,List.map_map,sum_map_toList,
      jobs,sum_disjiUnion,sum_map]
    apply sum_congr rfl
    intro i _
    rw [shift]
    simp [fee,through,sumAt,node,hb,Function.Embedding.sectR]
  · simp only [Run.added,if_true,List.map_map,sum_map_toList,bills,jobs,sum_disjiUnion,sum_map]
    apply sum_congr rfl
    intro i _
    rw [shift]
    cases he : (f i).joined <;>
      simp [fee,through,sumAt,node,hb,he,Function.Embedding.sectR,
        extended,sumRank,sum_range_succ]

theorem allowances [Fintype ι] [DecidableEq ι] (s : Bool) (A : Finset ι)
    (f : ι → Run) (r : Ranks ι) :
    ∑ i, a.allowance s A f r i =
      if s = a.side then (Run.added A f r a.bill).count a.index else 0 := by
  by_cases hs : s = a.side
  · subst s
    rw [if_pos rfl,← a.fees]
    simp only [allowance,← sum_filter]
    congr 1
    ext
    simp
  · rw [if_neg hs]
    exact sum_eq_zero (fun i _ => a.off s hs A f r i)

#print axioms allowances

end Cut.Join.Grid.Ticket
