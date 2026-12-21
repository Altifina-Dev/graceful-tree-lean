import Cut.PathsWidth

/-!
Quantitative choice of intermediate marks. Choose theta equal to 1/n,
w the integer part of the full width's square root, c the integer part
of w/n² and a the integer part of w/(2n). Use l = w−c, which rounds the
ideal width upwards.
-/

namespace Cut.Opening
open List Exchange

structure Scale (W : ℤ) (w n a c e t r : ℕ) : Prop where
  lower : (w : ℤ)*w ≤ W
  upper : W < (w+1 : ℤ)*(w+1)
  small : 20 ≤ n
  many : 2000*n ≤ a
  trial : a = w/(2*n)
  decrease : c = w/(n*n)
  sparse : 1000*e ≤ c
  charge : 100*(t*r) ≤ a*a

namespace Scale

variable {W : ℤ} {w n a c e t r : ℕ} (h : Scale W w n a c e t r)

include h

theorem product : 4*(a*a) ≤ w*c+w ∧ w*c ≤ 4*((a+1)*(a+1)) := by
  have hn := h.small
  have hn' : 0 < n*n := Nat.mul_pos (by omega) (by omega)
  have ha : 2*n*a ≤ w := by rw [h.trial]; exact Nat.mul_div_le _ _
  have hb : w < 2*n*(a+1) := by
    rw [h.trial]
    exact Nat.lt_mul_div_succ _ (by omega)
  have hc : n*n*c ≤ w := by rw [h.decrease]; exact Nat.mul_div_le _ _
  have hd : w < n*n*(c+1) := by
    rw [h.decrease]
    exact Nat.lt_mul_div_succ _ hn'
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hn'
    have h₁ := Nat.mul_self_le_mul_self ha
    have h₂ := Nat.mul_le_mul_left w (Nat.le_of_lt hd)
    linarith only [h₁,h₂]
  · apply Nat.le_of_mul_le_mul_left _ hn'
    have h₁ := Nat.mul_self_le_mul_self (Nat.le_of_lt hb)
    have h₂ := Nat.mul_le_mul_left w hc
    linarith only [h₁,h₂]

theorem sizes : 400*w ≤ a*a ∧ 5*c ≤ a ∧ c ≤ w := by
  have hn := h.small
  have hm := h.many
  have ha : w < 2*n*(a+1) := by
    rw [h.trial]
    exact Nat.lt_mul_div_succ _ (by omega)
  have hc : n*n*c ≤ w := by rw [h.decrease]; exact Nat.mul_div_le _ _
  have he : c ≤ w := by rw [h.decrease]; exact Nat.div_le_self _ _
  have hm' := Nat.mul_le_mul_right a hm
  have k := Nat.mul_le_mul_left n (Nat.mul_le_mul_right c hn)
  refine ⟨?_,?_,he⟩
  · linarith only [hm',ha,Nat.mul_le_mul_left n (show 1 ≤ a by omega), Nat.zero_le n]
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    linarith only [k,hc,ha,Nat.mul_le_mul_left n (show 1 ≤ a by omega)]

theorem cost {A : ℤ} {l : ℕ} (hl : l+c = w)
    (bounds :
      let E := 4*(l : ℤ)*e + 5*(e : ℤ)*e + 6*t*r
      W-(l : ℤ)*l-E ≤ A ∧ A ≤ W-(l : ℤ)*l+E) :
    7*((a : ℤ)*a) ≤ A ∧ A ≤ 9*((a : ℤ)*a) := by
  have ha := h.many
  have hn := h.small
  have he := h.sparse
  have hp := h.product
  have hs := h.sizes
  have h₁ : (4 : ℤ)*(a*a) ≤ w*c+w := by exact_mod_cast hp.1
  have h₂ : (w : ℤ)*c ≤ 4*((a+1)*(a+1)) := by exact_mod_cast hp.2
  have h₃ : (400 : ℤ)*w ≤ a*a := by exact_mod_cast hs.1
  have h₄ : (5 : ℤ)*c*(5*c) ≤ a*a := by exact_mod_cast Nat.mul_self_le_mul_self hs.2.1
  have h₅ : (100 : ℤ)*(t*r) ≤ a*a := by exact_mod_cast h.charge
  have h₆ : (l : ℤ)*e ≤ w*e := by exact_mod_cast Nat.mul_le_mul_right e (show l ≤ w by omega)
  have h₇ : (e : ℤ)*e ≤ w*e := by exact_mod_cast Nat.mul_le_mul_right e (show e ≤ w by omega)
  have h₈ : (w : ℤ)*(1000*e) ≤ w*c := by exact_mod_cast Nat.mul_le_mul_left w he
  have h₉ : (40000 : ℤ)*a ≤ a*a := by
    exact_mod_cast Nat.mul_le_mul_right a (show 40000 ≤ a by omega)
  have h₁₀ : (l : ℤ) = w-c := by omega
  have h₁₁ : (40000 : ℤ) ≤ a := by omega
  dsimp only at bounds
  rw [h₁₀] at bounds h₆
  have h₁₂ : 0 ≤ (c : ℤ)*c := by positivity
  constructor <;> linarith only [bounds.1,bounds.2,h.lower,h.upper,h₁,h₂,h₃,h₄,h₅,h₆,h₇,
    h₈,h₉,h₁₁,h₁₂]

end Scale

theorem TrialRanks.window {t l e w n a c : ℕ} {s : Boundary}
    {x y z xs ys zs reserved prefixX extra dummy : List ℕ}
    (h : TrialRanks t l e s prefixX extra dummy)
    (f : Tails t e s x y z xs ys zs reserved)
    (sc : Scale (widthAt t x y z) w n a c e t s.held.length) (hl : l+c = w) :
    7*((a : ℤ)*a) ≤ -excess s.x s.y s.sums (s.held ++ s.active) ∧
      -excess s.x s.y s.sums (s.held ++ s.active) ≤ 9*((a : ℤ)*a) :=
  sc.cost hl (h.full_cost f)

#print axioms TrialRanks.window

end Cut.Opening
