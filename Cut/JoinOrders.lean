import Cut.JoinExceptions

/-!
Numerical sizes of both openings. The last unused block of the
outer opening changes the two list sizes by the same amount, so the
allocation does not disturb the prescribed imbalance.
-/

namespace Cut.Join.Grid

variable {m E B J K k h d l v T F s U V N : ℕ} {Δ : ℤ}

structure Bands (K J B E h : ℕ) : Prop where
  large : 200 ≤ J
  pos : 1 ≤ E
  unit : 2000000*J*E ≤ B
  stride : 10000*(K+1)*E ≤ B
  height : 40*B ≤ h

def anchor (h shift B m : ℕ) := h*h+h+2+shift + 32*(B*B)*m
def stop (h B m E K J T v : ℕ) := T + ((h+2)*K+1)*(E*m) + J*(h+B*m) + v

namespace Bands

variable (b : Bands K J B E h)
include b

theorem large_unit : 2000000*J ≤ B := (Nat.le_mul_of_pos_right _ b.pos).trans b.unit
theorem large_height : 1000000 ≤ h := by
  have := b.large_unit
  have := b.large
  have := b.height
  omega

theorem at_scale : K ≤ 10^7*B := by
  have := (Nat.le_mul_of_pos_right _ b.pos).trans b.stride
  norm_num
  omega

theorem tail (hk : k ≤ 20*(h+B*m)) (hv : v ≤ 2*k) :
    100*(stop h B m E K J T v - T) ≤ h*(h+B*m) := by
  have hh := b.large_height
  have hu := b.large_unit
  have hh' := b.height
  have h₁ : 10000*(((h+2)*K+1)*(E*m)) ≤ 2*(h*(h+B*m)) := by
    calc
      _ ≤ 10000*((2*h*(K+1))*(E*m)) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_right
        nlinarith
      _ = 2*(h*(10000*(K+1)*E*m)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_right _ b.stride).trans (Nat.le_add_left _ _)))
  have h₂ := Nat.mul_le_mul_right (h+B*m) (show 10000*J ≤ h by omega)
  have h₃ := Nat.mul_le_mul_right (h+B*m) hh
  rw [Nat.mul_assoc 10000] at h₂
  unfold stop
  omega

theorem outer_stop {shift : ℕ} (hk : k ≤ 20*(h+B*m)) (hv : v ≤ 2*k)
    (hs : shift ≤ 120*h) :
    stop h B m E K J (anchor h shift B m) v ≤ 2*(h*(h+B*m)) := by
  have ht := b.tail (T := anchor h shift B m) hk hv
  have hh := b.large_height
  have h₁ := Nat.mul_le_mul_right (B*m) b.height
  have h₂ := Nat.mul_le_mul_right h hh
  rw [Nat.mul_assoc 40,← Nat.mul_assoc B B m] at h₁
  unfold stop anchor at ht ⊢
  rw [Nat.mul_add h h,Nat.mul_assoc 32] at ht ⊢
  omega

theorem inner_stop (lb : h+B*m ≤ 64*k) (hk : k ≤ 20*(h+B*m))
    (near : J*q₀ d l ≤ J*k+k) (up : l ≤ 129*h) :
    stop h B m E K J (b₀ d l+6*k) 0 ≤ 131*(h*k) := by
  have ht := b.tail (T := b₀ d l+6*k) hk (v := 0) (by omega)
  have hh := b.large_height
  have hu := Nat.mul_le_mul_left h lb
  rw [show h*(64*k) = 64*(h*k) by ring] at hu
  have h₁ := Nat.mul_le_mul_right (q₀ d l-k) b.large
  rw [Nat.mul_sub,Nat.mul_sub] at h₁
  have h₂ : 200*b₀ d l ≤ 25929*(h*k) := by
    calc
      _ = (200*q₀ d l)*l := by rw [b₀,Nat.mul_assoc]
      _ ≤ (201*k)*(129*h) := Nat.mul_le_mul (by omega) up
      _ = _ := by ring
  have h₃ := Nat.mul_le_mul_right k hh
  unfold stop at ht ⊢
  omega

theorem old_room (fit : Scale.Fits (10^7) B m N h) (hk : k ≤ 20*(h+B*m))
    (hf : F ≤ 131*(h*k)+2*(h*(h+B*m))) :
    4*(2*F+6*k) ≤ N := by
  have hl := fit.lower
  unfold Scale.cost at hl
  have hh := Nat.mul_le_mul_right k b.large_height
  have hp := Nat.mul_le_mul_left h hk
  rw [show h*(20*(h+B*m)) = 20*(h*(h+B*m)) by ring] at hp
  omega

end Bands

structure Sizes (k F s U V : ℕ) (Δ : ℤ) : Prop where
  some : 0 < s
  few : 100*s ≤ k
  room : 2*k-1 ≤ U
  width : U = F+(k-s)
  balance : (U:ℤ)-V = k-1+Δ
  bound : U+V ≤ 2*F+2*k

theorem Sizes.shift (h : Sizes k F s U V Δ) (v : ℕ) :
    Sizes k (F+v) s (U+v) (V+v) Δ := by
  obtain ⟨_,_,_,_,_,_⟩ := h
  constructor <;> omega

theorem initial_sizes (hm : 3 ≤ m) (hg : 5000000*m ≤ k)
    (h₁ : -(m:ℤ)-1 ≤ Δ) (h₂ : Δ ≤ (m:ℤ)+1)
    (hf : 2*k ≤ F) (hs : 0 < s) (small : s ≤ m+1) :
    ∃ U V, Sizes k F s U V Δ := by
  refine ⟨F+(k-s),((F:ℤ)-Δ-s+1).toNat,hs,by omega,by omega,rfl,?_,?_⟩ <;> omega

#print axioms Bands.outer_stop
#print axioms Bands.inner_stop
#print axioms Bands.old_room
#print axioms initial_sizes

end Cut.Join.Grid
