import Cut.Return

/-! The two energy estimates for a spider, in integer form. The center is
not included in the lists of arm vertices. Each arm starts from that center. -/

namespace Cut.Spider
open List

abbrev Pair := ℕ × ℕ
abbrev Arms := List (List ℕ)

def chain (c : ℕ) : List ℕ → List Pair
  | [] => []
  | v :: vs => (c,v) :: chain v vs

def links (c : ℕ) (as : Arms) := as.flatMap (chain c)

def weight (w : ℕ → ℤ) (e : Pair) := w e.1 + w e.2

def length (e : Pair) : ℕ := ((e.1 : ℤ) - e.2).natAbs

def bound (l : ℕ) : ℤ := (((l + 1)^2/4 : ℕ) : ℤ)

theorem bound_nn (l : ℕ) : 0 ≤ bound l := by unfold bound; omega

theorem bound_mono {l k : ℕ} (h : l ≤ k) : bound l ≤ bound k := by
  have hh := Nat.pow_le_pow_left (Nat.succ_le_succ h) 2
  simp only [Nat.succ_eq_add_one] at hh
  unfold bound
  omega

theorem bridge_nn (x y : ℤ) (xs : List ℤ) : 0 ≤ bridge x xs y := by
  induction xs generalizing x with
  | nil => exact sq_nonneg _
  | cons a xs ih => exact add_nonneg (sq_nonneg _) (ih a)

theorem expand_arm (w : ℕ → ℤ) (xs : List ℕ) (c : ℕ) :
    bridge (w c) (xs.map w) 0 + mass ((chain c xs).map (weight w)) ≤
      2 * (w c)^2 + 4 * mass (xs.map w) := by
  induction xs generalizing c with
  | nil => simp [chain,bridge,mass]; nlinarith
  | cons x xs ih =>
    simp only [chain,map_cons,bridge,mass_cons,weight]
    nlinarith only [ih x]

theorem arm (w : ℕ → ℤ) (c : ℕ) (hc : w c = 0)
    {l : ℕ} {xs : List ℕ} (hl : xs.length ≤ l) :
    2 * mass (xs.map w) + bound l * mass ((chain c xs).map (weight w)) ≤
      bound l * (4 * mass (xs.map w)) := by
  have hf := expand_arm w xs c
  rw [hc] at hf
  have h := return_cost (xs.map w)
  rw [length_map] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right (bound_mono hl) (bridge_nn _ _ _))
  nlinarith only [h',mul_le_mul_of_nonneg_left hf (bound_nn l)]

theorem forest (w : ℕ → ℤ) (c : ℕ) (hc : w c = 0)
    {l : ℕ} {as : Arms} (hl : ∀ xs ∈ as, xs.length ≤ l) :
    2 * mass (as.flatten.map w) + bound l * mass ((links c as).map (weight w)) ≤
      bound l * (4 * mass (as.flatten.map w)) := by
  induction as with
  | nil => simp [links,mass]
  | cons xs as ih =>
    obtain ⟨hl,rest⟩ := forall_mem_cons.mp hl
    have h : links c (xs :: as) = chain c xs ++ links c as := rfl
    rw [flatten_cons,h,map_append,map_append,mass_append,mass_append]
    nlinarith only [arm w c hc hl,ih rest]

theorem compare (es : List Pair) (r w : ℕ → ℤ) (bad : Pair → Bool)
    (t : ℤ) (hn : ∀ e ∈ es, 0 ≤ r (length e))
    (ht : ∀ e ∈ es, r (length e) ≤ 2*t)
    (hs : ∀ e ∈ es, bad e = false → r (length e) ≤ weight w e) :
    mass ((es.map length).map r) ≤ mass (es.map (weight w)) +
      4*t^2*((es.filter bad).length : ℤ) := by
  induction es with
  | nil => simp [mass]
  | cons e es ih =>
    obtain ⟨hn,hn'⟩ := forall_mem_cons.mp hn
    obtain ⟨ht,ht'⟩ := forall_mem_cons.mp ht
    obtain ⟨hs,hs'⟩ := forall_mem_cons.mp hs
    have H := ih hn' ht' hs'
    rw [map_cons,map_cons,map_cons,mass_cons,mass_cons,filter_cons]
    cases he : bad e with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      nlinarith only [H,hn,hs he]
    | true =>
      simp only [if_true,length_cons,Nat.cast_add,Nat.cast_one]
      nlinarith only [H,hn,ht,sq_nonneg (weight w e)]

theorem estimate {K t H X Y Z : ℤ} (hk : 1 ≤ K) (ht : 0 ≤ t) (hh : 0 ≤ H)
    (hx : 3*X = t*(t+1)*(2*t+1)) (hy : 6*Y = 2*t*(2*t+1)*(4*t+1))
    (upper : 2*X + K*Z ≤ K*(4*X)) (lower : Y ≤ Z + 4*t^2*H) :
    2*(t+1) ≤ 3*K*(1+2*H) := by
  have hk' : 0 ≤ K := by omega
  by_cases ht0 : t = 0
  · rw [ht0]
    nlinarith only [hk,mul_nonneg hk' hh]
  have h : 0 < t*(2*t+1) := mul_pos (by omega) (by omega)
  apply le_of_mul_le_mul_left _ h
  have he : 4*X - Y = t*(2*t+1) := by linarith
  have h' : Y ≤ Z + 2*t*(2*t+1)*H := by
    nlinarith only [lower,mul_nonneg ht hh]
  have hf : 2*X ≤ K * (t*(2*t+1) + 2*t*(2*t+1)*H) := by
    have h'' : 4*X ≤ Z + (t*(2*t+1) + 2*t*(2*t+1)*H) := by omega
    nlinarith only [upper,mul_le_mul_of_nonneg_left h'' hk']
  nlinarith only [hf,hx]

theorem measure {as : Arms} {l c t : ℕ} (hl : 1 ≤ l)
    (len : ∀ xs ∈ as, xs.length ≤ l) (w r : ℕ → ℤ) (bad : Pair → Bool)
    (hc : w c = 0)
    (hx : 3 * mass (as.flatten.map w) = (t : ℤ)*(t+1)*(2*t+1))
    (hy : 6 * mass (((links c as).map length).map r) = 2*(t : ℤ)*(2*t+1)*(4*t+1))
    (hn : ∀ e ∈ links c as, 0 ≤ r (length e))
    (ht : ∀ e ∈ links c as, r (length e) ≤ 2*(t : ℤ))
    (hs : ∀ e ∈ links c as, bad e = false → r (length e) ≤ weight w e) :
    2*((t : ℤ)+1) ≤ 3 * bound l * (1+2*(((links c as).filter bad).length : ℤ)) :=
  estimate (show (1 : ℤ) ≤ bound l from bound_mono hl) (by omega) (by omega)
    hx hy (forest w c hc len) (compare _ _ _ _ _ hn ht hs)

end Cut.Spider

#print axioms Cut.Spider.measure
