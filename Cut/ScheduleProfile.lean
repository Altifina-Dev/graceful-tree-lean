import Cut.ScheduleSpacing

/-!
Scalar criterion for a direct opening. It suffices to control the
squared width and the two prefix discrepancies, with the separation
of prescribed entries. No sequence of cuts is an input.
-/

namespace Cut.Opening.Prepare.Schedule
open List

structure Profile (U V p k B D N d l F z g n : ℕ) (Δ : ℤ) (s : ℕ)
    (px py pm : List ℕ) (es : List Edge) : Prop where
  placed : Placed U V p k px py pm es
  bottom : Bottom U V k d l px py es
  top : Top U V p k Δ (stop U px F (height (measured px py es) F) n z) s px py pm es
  spacing : Spacing d g px py es
  size : Size n D
  scale : 1000000*n*n ≤ g
  long : n*n+1 ≤ l
  space : (first d l).t+3*n*(first d l).w ≤ F
  width : ∀ t, (first d l).t ≤ t → t ≤ F →
    let W := measured px py es
    let w := height W t
    0 ≤ W t ∧ 100000*n*n+2*N ≤ w ∧ 4*w ≤ t ∧
    80*t ≤ (B+1)*w ∧ (speed n : ℤ)*(2*discrepancy px py es t+1) ≤ w
  finish :
    let w := height (measured px py es) F
    z ≤ w+2*unit w n ∧ w ≤ z+2*unit w n ∧
    4*F ≤ 4*V+w ∧ 8*F ≤ 4*(U+V-k)+w

namespace Profile

variable {U V p k B D N d l F z g n s : ℕ} {Δ : ℤ} {px py pm : List ℕ} {es : List Edge}

local notation "W" => measured px py es
local notation "beg" => first d l
local notation "fin" => stop U px F (height W F) n z

variable (h : Profile U V p k B D N d l F z g n Δ s px py pm es)
include h

theorem slow : Slow W (beg).t F (speed n) := by
  refine slow_of_counts h.placed.sums (fun t a b => (h.width t a b).1) ?_
  intro t a b
  have he := (h.width t a.le b).2.2.2.2
  unfold discrepancy at he
  dsimp only
  rw [← sub_sub]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (abs_nonneg _)) (by decide : (0 : ℤ) ≤ 2)) _)
    (Int.natCast_nonneg _)).trans he

theorem localTest (t : ℕ) (a : (beg).t ≤ t) (b : t ≤ F) :
    Balance px py es t (height W t) (tol (height W t) n) := by
  obtain ⟨_,many,deep,_,dis⟩ := h.width t a b
  have hl := h.long
  have hd : d ≤ (beg).t :=
    ((show d ≤ 2*d+1 by omega).trans
      (Nat.le_mul_of_pos_right _ (show 0 < l by omega))).trans
      (Nat.le_mul_of_pos_right _ (show 0 < l by omega))
  exact local_balance h.spacing h.placed.x h.placed.y h.placed.sums h.size.large
    (by omega) h.scale deep (hd.trans a) dis

theorem data : Data U V k n D N B px py es beg fin := by
  have hn := h.size.large
  have pn : 0 < n := by omega
  have space := h.space
  have le : (beg).t ≤ F := by omega
  obtain ⟨init,_,left⟩ := initial h.bottom h.placed.sums h.long pn
  have w₀ := h.width (beg).t le_rfl le
  have w₁ := h.width F le le_rfl
  have small := (precision hn
    (show 100*n*n ≤ height W F by
      linarith only [w₁.2.1,Nat.zero_le N,Nat.zero_le (n*n)])).2.2
  have pos : 0 < 100000*n*n := by positivity
  obtain ⟨a,b,c,u⟩ := h.finish
  obtain ⟨right,final⟩ := terminal h.placed h.top (h.localTest F le le_rfl)
    (by have := w₁.2.1; omega) a b (by omega)
  refine ⟨h.size,h.slow,?_,fun t l r => (h.width t l r).2.2.2.1,?_,
    h.localTest,?_,left,right,init,final,?_⟩
  · intro t lo hi
    linarith only [(h.width t lo hi).2.1,Nat.zero_le (n*n)]
  · have eq := (initial h.bottom h.placed.sums h.long pn).2.1
    have low := (floor w₀.1).1
    have upper : height W (beg).t ≤ (beg).w := by
      by_contra! hgt
      have ne : 0 ≤ (d : ℤ)*(d-1 : ℤ) := by
        by_cases dz : d = 0
        · simp [dz]
        exact mul_nonneg (by omega) (by omega)
      have hi := mul_self_le_mul_self
        (show (0 : ℤ) ≤ (beg).w+1 by omega)
        (show ((beg).w : ℤ)+1 ≤ height W (beg).t by omega)
      linarith only [eq,ne,low,hi,Int.natCast_nonneg (beg).w]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ upper) _).trans space
  · exact h.top.sizes.symm ▸ Nat.le_add_right _ _
  · intro t lo
    change t+2*height W t ≤ F → t+height W t ≤ V ∧ 2*t+height W t ≤ U+V-k
    intro hi
    have q := (h.slow.compare lo.le (show t ≤ F by omega) le_rfl).1
    have pn' : 0 < speed n := by unfold speed; positivity
    have f : height W F ≤ height W t + 1 + (F-t) := by
      have := Nat.le_mul_of_pos_left (height W F-(height W t+1)) pn'
      rw [Nat.mul_sub] at this
      omega
    have := (h.width t lo.le (by omega)).2.1
    omega

end Profile
end Cut.Opening.Prepare.Schedule
