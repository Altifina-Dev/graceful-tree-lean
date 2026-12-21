import Cut.JoinBoth

/-!
Prescribed marks. Order their predecessors by rank, then assign
the marks in the same order with spacing g. Both the positions
and their sums with the predecessors have spacing at least g.
-/

namespace Cut.Join.Grid

open Finset

variable {m E B J K k h d l v T F s U V N g low top : ℕ} {Δ : ℤ} {ys : List ℕ}

def lowBand (T h K R : ℕ) := T + h*K*R
def topBand (T h K R : ℕ) := T + ((h+2)*K+1)*R

def below (ys : List ℕ) (y : ℕ) := (ys.toFinset.filter (· < y)).card

theorem below_bound (ys : List ℕ) (y : ℕ) : below ys y ≤ ys.length :=
  (card_filter_le _ _).trans ys.toFinset_card_le

theorem below_strict {x y : ℕ} (hx : x ∈ ys) (lt : x < y) : below ys x < below ys y := by
  apply card_lt_card
  have sub : ys.toFinset.filter (· < x) ⊆ ys.toFinset.filter (· < y) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,Nat.lt_trans (mem_filter.mp h).2 lt⟩
  apply (ssubset_iff_of_subset sub).mpr
  exact ⟨x,mem_filter.mpr ⟨List.mem_toFinset.mpr hx,lt⟩,by simp⟩

def markRank (F k g : ℕ) (ys : List ℕ) (y : ℕ) := F-k/2 + g*below ys y

theorem mark_separated (F k g : ℕ) (hd : ys.Nodup) :
    (ys.map (markRank F k g ys)).Pairwise (separated g) ∧
    (ys.map (fun y => markRank F k g ys y + y)).Pairwise (separated g) := by
  have step (x y : ℕ) (hx : x ∈ ys) (hlt : x < y) :
      markRank F k g ys x + g ≤ markRank F k g ys y := by
    have := Nat.mul_le_mul_left g (below_strict hx hlt)
    rw [Nat.mul_succ] at this
    unfold markRank
    omega
  constructor <;> apply List.pairwise_map.mpr <;> apply hd.pairwise_of_forall_ne
  · intro x hx y hy hn
    exact (Nat.lt_or_gt_of_ne hn).imp (step x y hx) (step y x hy)
  · intro x hx y hy hn
    rcases Nat.lt_or_gt_of_ne hn with lt | lt
    · have := step x y hx lt
      left
      omega
    · have := step y x hy lt
      right
      omega

structure Marks (U V k F g top : ℕ) (ys : List ℕ) (f : ℕ → ℕ) : Prop where
  lag : ∀ y ∈ ys, 13*k ≤ 10*(U-f y) ∧ 10*(U-f y) ≤ 16*k
  window : ∀ y ∈ ys, U-(2*k-1) ≤ f y ∧ f y < F
  fresh : ∀ y ∈ ys, top+g ≤ f y ∧ 2*top+g ≤ f y+y
  sums : ∀ y ∈ ys, f y+y < U+V-k
  vertices : (ys.map f).Pairwise (separated g)
  edges : (ys.map (fun y => f y+y)).Pairwise (separated g)

theorem mark (sz : Sizes k F s U V Δ) (im : Δ ≤ (m:ℤ)+1) (hm : 3 ≤ m)
    (tiny : 5000000*m ≤ k) (hg : g ≤ k)
    (hd : ys.Nodup) (span : ∀ y ∈ ys, low ≤ y ∧ y < top)
    (h₁ : top ≤ low+k) (h₂ : top+5*k ≤ F)
    (h₃ : 100*(g*ys.length) ≤ k) :
    Marks U V k F g top ys (markRank F k g ys) := by
  have few := sz.few
  have width := sz.width
  have bal := sz.balance
  have b (y : ℕ) : 100*(g*below ys y) ≤ k :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (below_bound ys y))).trans h₃
  obtain ⟨v,e⟩ := mark_separated F k g hd
  refine ⟨?_,?_,?_,?_,v,e⟩ <;> intro y hy <;>
    have := b y <;> have := span y hy <;> unfold markRank <;> omega

theorem Bands.predecessors (b : Bands K J B E h) (lb : h+B*m ≤ 64*k)
    (ub : k ≤ 20*(h+B*m)) (v T : ℕ) :
    topBand T h K (E*m) ≤ lowBand T h K (E*m)+k ∧
    topBand T h K (E*m)+5*k ≤ stop h B m E K J T v := by
  constructor
  · have hs : 10000*((2*K+1)*(E*m)) ≤ 2*(B*m) := by
      calc
        _ ≤ 10000*((2*(K+1))*(E*m)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = 2*(10000*(K+1)*E*m) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right m b.stride)
    unfold topBand lowBand
    rw [show ((h+2)*K+1)*(E*m) = h*K*(E*m)+(2*K+1)*(E*m) by ring]
    omega
  · have := Nat.mul_le_mul_right (h+B*m) b.large
    unfold topBand stop
    omega

theorem Bands.marks (b : Bands K J B E h) (lb : h+B*m ≤ 64*k)
    (ub : k ≤ 20*(h+B*m)) (hm : 3 ≤ m) (hg : g ≤ E)
    (sz : Sizes k (stop h B m E K J T v) s U V Δ)
    (im : Δ ≤ (m:ℤ)+1) (hs : s ≤ m+1) (hd : ys.Nodup) (num : ys.length+1 = 2*s)
    (span : ∀ y ∈ ys, lowBand T h K (E*m) ≤ y ∧ y < topBand T h K (E*m)) :
    Marks U V k (stop h B m E K J T v) g (topBand T h K (E*m)) ys
      (markRank (stop h B m E K J T v) k g ys) := by
  have tiny := grid_small b.large b.unit lb
  have few := Nat.le_mul_of_pos_left m b.pos
  have lim := Nat.le_mul_of_pos_right E (show 0 < m by omega)
  obtain ⟨h₁,h₂⟩ := b.predecessors lb ub v T
  have h₃ := Nat.mul_le_mul hg (show ys.length ≤ 3*m by omega)
  rw [show E*(3*m) = 3*(E*m) by ring] at h₃
  exact mark sz im hm (by omega) (by omega) hd span h₁ h₂ (by omega)

#print axioms mark_separated
#print axioms Bands.marks

end Cut.Join.Grid
