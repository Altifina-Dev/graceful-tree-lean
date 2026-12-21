import Cut.CountClass
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Endpoint sums and the excess of the degree over two. -/

noncomputable section

namespace Cut.Count
open G57 Finset
open scoped Classical

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
  {N : ℕ}

def ends (w : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y => w x + w y,fun _ _ => add_comm ..⟩

omit [Fintype V] in
@[simp] theorem ends_pair (w : V → ℝ) (x y : V) :
    ends w s(x,y) = w x + w y := rfl

theorem endpoint_sum (T : SimpleGraph V) [DecidableRel T.Adj] (w : V → ℝ) :
    ∑ e ∈ T.edgeFinset, ends w e = ∑ x, (T.degree x : ℝ) * w x := by
  have one (e : Sym2 V) (he : e ∈ T.edgeFinset) :
      ends w e = ∑ x, if x ∈ e then w x else 0 := by
    induction e using Sym2.ind with
    | _ a b =>
      have hn := (T.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)).ne
      have hh (x : V) : (if x ∈ s(a,b) then w x else 0) =
          (if x = a then w x else 0) + (if x = b then w x else 0) := by
        simp only [Sym2.mem_iff]
        split_ifs <;> grind
      simp only [hh,sum_add_distrib,ends_pair,sum_ite_eq',mem_univ,if_true]
  rw [sum_congr rfl one,sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter,← T.incidenceFinset_eq_filter,sum_const,nsmul_eq_mul,
    T.card_incidenceFinset_eq_degree]

theorem edge_sum (T : SimpleGraph V) [DecidableRel T.Adj] (w : Sym2 V → ℝ) :
    ∑ e ∈ T.edgeFinset, w e = ∑ e : T.edgeSet, w e.val := by
  symm
  apply sum_bij (fun e _ => e.val)
  · exact fun e _ => SimpleGraph.mem_edgeFinset.mpr e.property
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun e he => ⟨⟨e,SimpleGraph.mem_edgeFinset.mp he⟩,mem_univ _,rfl⟩
  · exact fun _ _ => rfl

def excess (T : SimpleGraph V) [DecidableRel T.Adj] (x : V) : ℝ :=
  (T.degree x : ℝ) - 2

def upper (T : SimpleGraph V) [DecidableRel T.Adj] (x : V) : ℝ :=
  excess T x + if T.degree x = 1 then 1 else 0

theorem sum_excess (ht : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    ∑ x, excess T x = -2 := by
  have h : T.edgeFinset.card = Fintype.card V - 1 := by have := ht.card_edgeFinset; omega
  unfold excess
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.cast_sum,
    T.sum_degrees_eq_twice_card_edges,h,Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ Fintype.card V by omega)]
  norm_num
  ring

theorem sum_upper (ht : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    ∑ x, upper T x = (leaves T : ℝ) - 2 := by
  unfold upper
  rw [sum_add_distrib,sum_excess ht hn,sum_boole,leaves]
  ring

theorem excess_le (x : V) : excess T x ≤ upper T x := by
  unfold upper
  split <;> linarith

theorem upper_nn (ht : T.IsTree) (hn : 2 ≤ Fintype.card V) (x : V) :
    0 ≤ upper T x := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  have h := T.minDegree_le_degree x
  rw [ht.minDegree_eq_one_of_nontrivial] at h
  unfold upper excess
  split
  next e => rw [e]; norm_num
  next e =>
    have h' : (2 : ℝ) ≤ T.degree x := by exact_mod_cast (show 2 ≤ T.degree x by omega)
    linarith

theorem sum_abs_excess (ht : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    ∑ x, |excess T x| ≤ 2 * (leaves T : ℝ) - 2 := by
  have one (x : V) : |excess T x| ≤ 2 * upper T x - excess T x := by
    rw [abs_le]
    constructor <;> linarith [excess_le (T := T) x,upper_nn ht hn x]
  refine (sum_le_sum (s := univ) (fun x _ => one x)).trans ?_
  rw [sum_sub_distrib,← mul_sum,sum_excess ht hn,sum_upper ht hn]
  linarith

theorem off_center (ht : T.IsTree) (hn : 2 ≤ Fintype.card V)
    {c : V} (hc : T.maxDegree = T.degree c) :
    ∑ x ∈ univ.erase c, upper T x ≤ ((leaves T - T.maxDegree : ℕ) : ℝ) := by
  have a := sum_erase_add univ (upper T) (mem_univ c)
  rw [sum_upper ht hn] at a
  have b := excess_le (T := T) c
  unfold excess at b
  rw [hc]
  have h : (leaves T : ℝ) ≤ ((leaves T - T.degree c : ℕ) : ℝ) + T.degree c := by
    exact_mod_cast (show leaves T ≤ leaves T - T.degree c + T.degree c by omega)
  linarith

#print axioms endpoint_sum
#print axioms off_center

end Cut.Count
