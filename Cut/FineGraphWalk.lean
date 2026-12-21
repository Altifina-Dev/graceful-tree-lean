import Cut.FineGraphBase
import Cut.FinePassSign

/-!
Color a chain alternately from the side of its initial tip. Count
the endpoints on either side of the cut, with multiplicity over
the edges. This count equals the length of the chain when its
exceptional edges balance. Comparing with the alternating coloring
gives both the color of the final tip and the two side sizes.
-/

namespace Cut.Count

open List Join

def low (c x : ℕ) : Bool := decide (x ≤ c)

def alternating (b : Bool) : ℕ → Bool
  | 0 => b
  | n+1 => !alternating b n

variable {x y c : ℕ} {es : List Edge}

theorem equal_exceptions (bal : balance c es = 0) :
    (es.filter fun e => low c e.1 && low c e.2).length =
      (es.filter fun e => !low c e.1 && !low c e.2).length := by
  suffices he : balance c es =
      ((es.filter fun e => low c e.1 && low c e.2).length : ℤ) -
      (es.filter fun e => !low c e.1 && !low c e.2).length by omega
  clear bal
  induction es with
  | nil => simp [balance]
  | cons e es ih =>
    rw [show e :: es = [e] ++ es from rfl,balance_append,ih,singleton_append]
    by_cases hx : e.1 ≤ c <;> by_cases hy : e.2 ≤ c <;>
      simp [balance,missed,low,hx,hy] <;> omega

private theorem ends (h : Walk x y es) (l : ℕ → Bool) :
    2*(es.filter fun e => l e.1).length + (l y).toNat +
      (es.filter fun e => !l e.1 && !l e.2).length =
    es.length + (l x).toNat + (es.filter fun e => l e.1 && l e.2).length := by
  induction es generalizing x with
  | nil =>
    simp only [Walk,map_nil,nil_append,cons.injEq] at h
    simp [h.1]
  | cons e es ih =>
    simp only [Walk,map_cons,cons_append,cons.injEq] at h
    specialize ih h.2
    rw [h.1]
    cases hx : l e.1 <;> cases hy : l e.2 <;>
      simp [hx,hy] at ih ⊢ <;> omega

private theorem alternating_ends (a b : Bool) (n : ℕ) :
    2*((range n).filter fun i => alternating a i == b).length +
      (alternating a n == b).toNat = n + (a == b).toNat := by
  induction n with
  | zero => simp [alternating]
  | succ n ih =>
    rw [range_succ,filter_append,length_append,alternating]
    cases h : alternating a n <;> cases b <;> simp [h] at ih ⊢ <;> omega

theorem balanced_chain (h : Walk x y es) (bal : balance c es = 0) :
    alternating (low c x) es.length = low c y ∧
    ∀ b, ((range es.length).filter fun i => alternating (low c x) i == b).length =
      (es.filter fun e => low c e.1 == b).length := by
  have he := equal_exceptions bal
  have counts (b : Bool) :
      2*(es.filter fun e => low c e.1 == b).length + (low c y == b).toNat =
        es.length + (low c x == b).toNat := by
    have e := ends h (fun u => low c u == b)
    cases b <;> simp at e ⊢ <;> omega
  have unique (b : Bool) :
      (alternating (low c x) es.length == b).toNat = (low c y == b).toNat ∧
      ((range es.length).filter fun i => alternating (low c x) i == b).length =
      (es.filter fun e => low c e.1 == b).length := by
    have e := alternating_ends (low c x) b es.length
    have t := counts b
    have tiny (u : Bool) : u.toNat ≤ 1 := by cases u <;> decide
    have := tiny (alternating (low c x) es.length == b)
    have := tiny (low c y == b)
    omega
  refine ⟨?_,fun b => (unique b).2⟩
  have := (unique true).1
  cases ha : alternating (low c x) es.length <;> cases hb : low c y <;> simp [ha,hb] at *

#print axioms balanced_chain

end Cut.Count
