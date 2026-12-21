import Cut.Energy

/-! Exact integer first and last depth sums. We measure the second one
from the two exterior endpoints and the first one from the cut. -/

namespace Cut.Spider
open List

def ramp (t i : ℕ) : ℤ := (↑(t-i) : ℤ)

def rev (n i : ℕ) := n - 1 - i

theorem rev_range (n : ℕ) : (range n).map (rev n) = (range n).reverse := by
  conv => rhs; rw [range_eq_range',reverse_range']
  simp [rev]

theorem reverse_mass (n : ℕ) (f : ℕ → ℤ) :
    mass ((range n).map (fun i => f (rev n i))) = mass ((range n).map f) := by
  rw [← Function.comp_def,← map_map,rev_range,map_reverse,mass_reverse]

theorem ramp_total (t n : ℕ) (hn : t ≤ n) :
    6 * mass ((range n).map (ramp t)) = (t : ℤ)*(t+1)*(2*t+1) := by
  induction n generalizing t with
  | zero =>
    have : t = 0 := by omega
    simp [this,mass]
  | succ n ih =>
    cases t with
    | zero =>
      rw [range_succ,map_append,mass_append]
      have h : mass ([n].map (ramp 0)) = 0 := by simp [mass,ramp]
      rw [h,add_zero]
      exact ih 0 (Nat.zero_le _)
    | succ t =>
      rw [range_succ_eq_map,map_cons,map_map,mass_cons]
      have h : ramp (t+1) ∘ Nat.succ = ramp t := by funext i; simp [ramp]
      rw [h, show ramp (t+1) 0 = (t:ℤ)+1 by simp [ramp], Nat.cast_add,Nat.cast_one]
      nlinarith only [ih t (by omega)]

def inner (a t v : ℕ) := ramp t (if v < a then rev a v else v-a)
def outer (N t v : ℕ) := ramp t (min v (N-v))

theorem halves {n a t : ℕ} (ht : t ≤ a) (hn : a+t ≤ n)
    (w : ℕ → ℤ) (front back : ℕ → ℤ)
    (hf : ∀ i < a, w i = front i) (hb : ∀ i < n-a, w (a+i) = back i)
    (h₁ : mass ((range a).map front) = mass ((range a).map (ramp t)))
    (h₂ : mass ((range (n-a)).map back) = mass ((range (n-a)).map (ramp t))) :
    3 * mass ((range n).map w) = (t : ℤ)*(t+1)*(2*t+1) := by
  have h : range n = range a ++ (range (n-a)).map (a + ·) := by
    rw [← range_add,Nat.add_sub_of_le (by omega)]
  have he : (range a).map w = (range a).map front :=
    map_congr_left (fun i hi => hf i (mem_range.mp hi))
  have he' : (range (n-a)).map (w ∘ (a + ·)) = (range (n-a)).map back :=
    map_congr_left (fun i hi => hb i (mem_range.mp hi))
  rw [h,map_append,map_map,he,he',mass_append,h₁,h₂]
  linarith only [ramp_total t a ht,ramp_total t (n-a) (by omega)]

theorem inner_mass {N a t : ℕ} (ht : t ≤ a) (hn : a+t ≤ N+1) :
    3 * mass ((range (N+1)).map (inner a t)) = (t : ℤ)*(t+1)*(2*t+1) := by
  apply halves ht hn _ (fun i => ramp t (rev a i)) (ramp t)
  · intro i hi; simp [inner,hi]
  · intro i _; simp [inner]
  · apply reverse_mass
  · rfl

theorem outer_mass {N t : ℕ} (ht : 2*t ≤ N) :
    3 * mass ((range (N+1)).map (outer N t)) = (t : ℤ)*(t+1)*(2*t+1) := by
  apply halves (a := t) le_rfl (by omega) _ (ramp t) (fun i => ramp t (rev (N+1-t) i))
  · intro i hi; unfold outer ramp; omega
  · intro i hi; unfold outer ramp rev; omega
  · rfl
  · apply reverse_mass

def short (t d : ℕ) := ramp (2*t) (d-1)
def long (N t d : ℕ) := ramp (2*t) (N-d)

def colors (N : ℕ) := (range N).map Nat.succ

theorem short_mass {N t : ℕ} (ht : 2*t ≤ N) :
    6 * mass ((colors N).map (short t)) = 2*(t : ℤ)*(2*t+1)*(4*t+1) := by
  have he : short t ∘ Nat.succ = ramp (2*t) := by funext i; simp [short]
  rw [colors,map_map,he,ramp_total _ _ ht,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem long_mass {N t : ℕ} (ht : 2*t ≤ N) :
    6 * mass ((colors N).map (long N t)) = 2*(t : ℤ)*(2*t+1)*(4*t+1) := by
  have he : long N t ∘ Nat.succ = fun i => ramp (2*t) (rev N i) := by
    funext i
    change ramp _ (N - i.succ) = _
    rw [rev,show N-i.succ = N-1-i by omega]
  rw [colors,map_map,he,reverse_mass,ramp_total _ _ ht,Nat.cast_mul,Nat.cast_ofNat]
  ring

def same (a : ℕ) (e : Pair) : Bool := decide (e.1 < a ↔ e.2 < a)

theorem inner_edge {a t : ℕ} {e : Pair} (h : same a e = false) :
    short t (length e) ≤ weight (inner a t) e := by
  simp only [same,decide_eq_false_iff_not] at h
  unfold short length weight inner ramp rev
  split_ifs <;> omega

theorem outer_edge {N t : ℕ} {e : Pair} (h : e.1 ≤ N) (h' : e.2 ≤ N) :
    long N t (length e) ≤ weight (outer N t) e := by
  unfold long length weight outer ramp
  omega

end Cut.Spider

#print axioms Cut.Spider.inner_mass
#print axioms Cut.Spider.outer_mass
#print axioms Cut.Spider.short_mass
#print axioms Cut.Spider.long_mass
