import Cut.RestTails

/-!
Select the steps on which paths may rest. Three increasing counters
bound the number of direct steps, including when a single step passes
one of the transitions between width estimates.
-/

namespace Cut.Opening.Prepare.Rest
open List Relation Schedule

def flag (L P t : ℕ) := decide (t < 2*L ∨ P < t)

inductive Route (W : ℕ → ℤ) (L F n P : ℕ) : ℕ → List Bool → Prop
  | last {x} : L ≤ x → Step W n x F → Route W L F n P x []
  | next {x y flags} : L ≤ x → Step W n x y → Route W L F n P y flags →
      Route W L F n P x (flag L P x :: flags)

variable {W : ℕ → ℤ} {L F n P x y h T k H : ℕ} {flags : List Bool}

theorem Route.span (r : Route W L F n P x flags) (hn : 100 ≤ n) :
    L ≤ x ∧ x < F ∧ x+2*height W x ≤ F := by
  induction r with
  | last le s => have := s.1; have := (s.width hn).1; omega
  | next le s _ ih => have := s.1; have := (s.width hn).1; omega

private theorem forward (r : ReflTransGen (Step W n) L x) : L ≤ x := by
  induction r with
  | refl => exact le_rfl
  | tail _ s ih => exact ih.trans s.1.le

theorem routes (p : L < F) (walk : ReflTransGen (Step W n) L F) :
    ∃ flags, Route W L F n P L flags := by
  have aux (y : ℕ) (wk : ReflTransGen (Step W n) L y)
      (out : y = F ∨ ∃ flags, Route W L F n P y flags) :
      ∃ flags, Route W L F n P L flags := by
    induction wk with
    | refl => exact out.resolve_left p.ne
    | tail pre s ih =>
      apply ih
      right
      rcases out with eq | ⟨fl,rt⟩
      · subst_vars
        exact ⟨[],.last (forward pre) s⟩
      exact ⟨_,.next (forward pre) s rt⟩
  exact aux F walk (.inl rfl)

def cost (h T k x : ℕ) :=
  min (x/h) (2*h+1) + min (h*x/T) (h+1) + x/k

structure Lengths (W : ℕ → ℤ) (L F h T k H : ℕ) (P : ℕ) : Prop where
  start : L = h*h
  pos : 0 < h
  width : 0 < k
  span : F ≤ k*H
  low : ∀ t, L ≤ t → t ≤ F → t < 2*L → h ≤ 2*height W t
  middle : ∀ t, 2*L ≤ t → t ≤ T → P < t → t ≤ F → T ≤ h*height W t
  high : ∀ t, L ≤ t → t ≤ F → T ≤ t → k ≤ 2*height W t

private theorem increase (w : Lengths W L F h T k H P)
    (lo : L ≤ x) (hi : y ≤ F) (hn : 100 ≤ n) (s : Step W n x y) :
    cost h T k x + (flag L P x).toNat ≤ cost h T k y := by
  have hp := w.pos
  have pos := w.width
  have st := w.start
  have le := s.1
  have len := (s.width hn).1
  have a : x/h ≤ y/h := Nat.div_le_div_right le.le
  have b : h*x/T ≤ h*y/T := Nat.div_le_div_right (Nat.mul_le_mul_left h le.le)
  have c : x/k ≤ y/k := Nat.div_le_div_right le.le
  unfold cost flag
  by_cases test : x < 2*L ∨ P < x
  · rw [decide_eq_true test]
    change _ + 1 ≤ _
    by_cases small : x < 2*L
    · have low := w.low x lo (by omega) small
      have u : x/h < 2*h := (Nat.div_lt_iff_lt_mul hp).mpr
        (by linarith only [small,st])
      have v : x/h+1 ≤ y/h := by
        rw [← Nat.add_div_right _ hp]
        exact Nat.div_le_div_right (by omega)
      omega
    by_cases later : T ≤ x
    · have large := w.high x lo (by omega) later
      have v : x/k+1 ≤ y/k := by
        rw [← Nat.add_div_right _ pos]
        exact Nat.div_le_div_right (by omega)
      omega
    have mid := w.middle x (by omega) (by omega) (by omega) (by omega)
    have pt : 0 < T := by omega
    have u : h*x/T < h := (Nat.div_lt_iff_lt_mul pt).mpr
      (Nat.mul_lt_mul_of_pos_left (by omega) hp)
    have v : h*x/T+1 ≤ h*y/T := by
      rw [← Nat.add_div_right _ pt]
      apply Nat.div_le_div_right
      linarith only [mid,Nat.mul_le_mul_left h (show x+2*height W x ≤ y by omega),Nat.zero_le T]
    omega
  rw [decide_eq_false test]
  change _ + 0 ≤ _
  omega

theorem Route.bound (r : Route W L F n P x flags) (w : Lengths W L F h T k H P)
    (hn : 100 ≤ n) : directCount flags+1 ≤ 3*h+H+3 := by
  suffices cost h T k x + directCount flags ≤ 3*h+H+2 by omega
  induction r with
  | @last a _ s =>
    have le := s.1
    have cap : a/k < H := (Nat.div_lt_iff_lt_mul w.width).mpr
      ((le.trans_le w.span).trans_eq (Nat.mul_comm k H))
    rw [directCount,cost]
    omega
  | next lo s r ih =>
    have move := increase w lo (r.span hn).2.1.le hn s
    rw [directCount]
    omega

end Cut.Opening.Prepare.Rest
