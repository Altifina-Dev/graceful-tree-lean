import Cut.SpiderGraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Recover degrees from the two permutations in the spider model. -/
namespace Cut.Spider
open List SimpleGraph

variable {V : Type*} [DecidableEq V]

def uses (v : V) (xs : List (V × V)) :=
  ((xs.map unordered).filter fun e => decide (v ∈ e)).length

theorem uses_cons (v : V) (e : V × V) (xs : List (V × V)) :
    uses v (e :: xs) = (if v = e.1 ∨ v = e.2 then 1 else 0) + uses v xs := by
  rcases e with ⟨x,y⟩
  simp only [uses,map_cons,filter_cons,unordered,decide_eq_true_eq,Sym2.mem_iff]
  split <;> simp [Nat.add_comm]

theorem uses_append (v : V) (xs ys : List (V × V)) :
    uses v (xs ++ ys) = uses v xs + uses v ys := by
  simp [uses]

theorem uses_arm (v c : V) (xs : List V) :
    uses v (steps c xs) ≤ (if v = c then 1 else 0) + 2 * xs.count v := by
  induction xs generalizing c with
  | nil => simp [uses,steps]
  | cons x xs ih =>
    have h := ih x
    rw [steps,uses_cons,count_cons]
    simp only [beq_iff_eq]
    split_ifs at * <;> first | omega | grind

theorem uses_center (c : V) (as : List (List V)) (h : ∀ xs ∈ as, xs ≠ []) :
    as.length ≤ uses c (paths c as) := by
  induction as with
  | nil => simp
  | cons xs as ih =>
    have ha := ih (fun ys hy => h _ (mem_cons_of_mem _ hy))
    obtain ⟨x,xs,rfl⟩ := exists_cons_of_ne_nil (h _ (mem_cons_self ..))
    unfold paths at *
    rw [flatMap_cons,uses_append,steps,uses_cons,if_pos (Or.inl rfl),length_cons]
    omega

theorem uses_all (v c : V) (as : List (List V)) :
    uses v (paths c as) ≤ (if v = c then as.length else 0) + 2 * as.flatten.count v := by
  induction as with
  | nil => simp [uses,paths]
  | cons xs as ih =>
    have h := uses_arm v c xs
    unfold paths at *
    rw [flatMap_cons,uses_append,flatten_cons,count_append,length_cons]
    split_ifs at * <;> omega

theorem read_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (v : V) (xs : List (V × V)) (h : (xs.map unordered).Perm G.edgeFinset.toList) :
    uses v xs = G.degree v := by
  let b := fun e : Sym2 V => decide (v ∈ e)
  have he := (h.filter b).length_eq
  unfold uses
  rw [he,← card_incidenceFinset_eq_degree,incidenceFinset_eq_filter]
  rw [← toFinset_card_of_nodup (G.edgeFinset.nodup_toList.filter b)]
  congr 1
  ext e
  simp [b]

end Cut.Spider

#print axioms Cut.Spider.read_degree
